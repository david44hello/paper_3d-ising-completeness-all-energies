-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Screen

/-!
# Finitely many values: the error is the mean conditional covariance and the `L¹` distance of the densities to step functions
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter

section
variable {V : Type} [Fintype V] [DecidableEq V] {N r q : ℕ}

/-- The density of the data weighted by `F`. -/
noncomputable def dens (W : Row V → ℝ) (s : Fin N → V) (α : Fin N → ℝ) (F : Row V → ℝ) (y : Fin N → ℝ) : ℝ :=
  meanW W fun σ => shiftD (sig s α σ) y * F σ

variable (W : Row V → ℝ) (s : Fin N → V) (α : Fin N → ℝ)

theorem integrable_dens (F : Row V → ℝ) : Integrable (dens W s α F) (stdN (Fin N)) := by
  unfold dens meanW
  exact (integrable_finset_sum _ fun σ _ => ((integrable_shiftD _).mul_const _).const_mul _).div_const _

/-- The integral of the weighted density against a bounded function of the data. -/
theorem integral_dens_mul (F : Row V → ℝ) (χ : (Fin N → ℝ) → ℝ) (hχ : Measurable χ) (M : ℝ) (hM : ∀ y, |χ y| ≤ M) :
    ∫ y, dens W s α F y * χ y ∂(stdN (Fin N)) =
      meanW W fun σ => F σ * ∫ n, χ (fun p => sig s α σ p + n p) ∂(stdN (Fin N)) := by
  have h1 : ∀ y, dens W s α F y * χ y = meanW W fun σ => F σ * (shiftD (sig s α σ) y * χ y) := by
    intro y
    unfold dens
    rw [← meanW_mul_const]
    congr 1
    funext σ
    ring
  simp only [h1]
  rw [← meanW_integral W (fun σ y => F σ * (shiftD (sig s α σ) y * χ y)) fun σ =>
    (integrable_shiftD_mul _ _ hχ M hM).const_mul _]
  congr 1
  funext σ
  rw [integral_const_mul, integral_shift _ _ hχ]

theorem integral_dens (F : Row V → ℝ) : ∫ y, dens W s α F y ∂(stdN (Fin N)) = meanW W F := by
  have := integral_dens_mul W s α F (fun _ => 1) measurable_const 1 (by simp)
  simpa using this

variable {W}

theorem dens_one_pos (hW : ∀ σ, 0 < W σ) (y : Fin N → ℝ) : 0 < dens W s α (fun _ => 1) y := by
  unfold dens meanW
  have h1 : (Finset.univ : Finset (Row V)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  exact div_pos (Finset.sum_pos (fun σ _ => mul_pos (hW σ) (mul_pos (shiftD_pos _ _) one_pos)) h1)
    (Finset.sum_pos (fun σ _ => hW σ) h1)

theorem dens_eq (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) (F : Row V → ℝ) (y : Fin N → ℝ) :
    dens W s α F y = dens W s α (fun _ => 1) y * meanW (tiltW (dataField s α y) W) F := by
  unfold dens
  rw [density_eq h₀ hz]
  simp only [mul_one]

theorem abs_dens_le (h₀ : ∀ σ, 0 ≤ W σ) (F : Row V → ℝ) (M : ℝ) (hF : ∀ σ, |F σ| ≤ M) (y : Fin N → ℝ) :
    |dens W s α F y| ≤ M * dens W s α (fun _ => 1) y := by
  unfold dens
  refine (abs_meanW_le h₀).trans ?_
  rw [← meanW_const_mul]
  refine meanW_mono h₀ fun σ => ?_
  rw [abs_mul, abs_of_pos (shiftD_pos _ _), mul_one, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hF σ) (shiftD_pos _ _).le

/-- The probability of the value `x`, given the spins. -/
noncomputable def binProb (s : Fin N → V) (α : Fin N → ℝ) (U : Matrix (Fin r) (Fin N) ℝ) (bin : (Fin r → ℝ) → Fin q)
    (x : Fin q) (σ : Row V) : ℝ :=
  (stdN (Fin r)).real {z | bin (fun c => U.mulVec (sig s α σ) c + z c) = x}

/-- The integral of the weighted density over the bin `x`. -/
theorem bin_integral (U : Matrix (Fin r) (Fin N) ℝ) (hU : U * U.transpose = 1) (bin : (Fin r → ℝ) → Fin q)
    (hbin : Measurable bin) (x : Fin q) (F : Row V → ℝ) :
    ∫ y in {y | bin (U.mulVec y) = x}, dens W s α F y ∂(stdN (Fin N)) =
      meanW W fun σ => F σ * binProb s α U bin x σ := by
  classical
  have hms : MeasurableSet {y : Fin N → ℝ | bin (U.mulVec y) = x} :=
    (hbin.comp (measurable_mulVec U)) (MeasurableSet.singleton x)
  rw [← integral_indicator hms]
  have h1 : ∀ y, Set.indicator {y : Fin N → ℝ | bin (U.mulVec y) = x} (dens W s α F) y =
      dens W s α F y * Set.indicator {y : Fin N → ℝ | bin (U.mulVec y) = x} (fun _ => 1) y := by
    intro y
    by_cases hy : y ∈ {y : Fin N → ℝ | bin (U.mulVec y) = x}
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  simp only [h1]
  rw [integral_dens_mul W s α F _ (measurable_const.indicator hms) 1 fun y => by
    by_cases hy : y ∈ {y : Fin N → ℝ | bin (U.mulVec y) = x} <;> simp [Set.indicator, hy]]
  congr 1
  funext σ
  congr 1
  unfold binProb
  have hms' : MeasurableSet {z : Fin r → ℝ | bin (fun c => U.mulVec (sig s α σ) c + z c) = x} :=
    (hbin.comp (measurable_pi_iff.2 fun c => measurable_const.add (measurable_pi_apply c))) (MeasurableSet.singleton x)
  have hmap : (stdN (Fin N)).map (fun y => U.mulVec y) = stdN (Fin r) := by
    rw [stdN_map_eq U (1 : Matrix (Fin r) (Fin r) ℝ) (by rw [hU, Matrix.transpose_one, Matrix.mul_one])]
    simp only [Matrix.one_mulVec, Measure.map_id']
  rw [← hmap, map_measureReal_apply (measurable_mulVec U) hms',
    ← integral_indicator_one (measurable_mulVec U hms')]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  simp only [Set.indicator, Set.mem_setOf_eq, Set.mem_preimage, Pi.one_apply]
  have : U.mulVec (fun p => sig s α σ p + n p) = fun c => U.mulVec (sig s α σ) c + U.mulVec n c :=
    Matrix.mulVec_add U (sig s α σ) n
  rw [this]

/-- The `L¹` distance of a function of the data to the step functions on the bins. -/
noncomputable def stepErr (U : Matrix (Fin r) (Fin N) ℝ) (bin : (Fin r → ℝ) → Fin q) (G : (Fin N → ℝ) → ℝ) : ℝ :=
  ∫ y, |G y - (∫ z in {z | bin (U.mulVec z) = bin (U.mulVec y)}, G z ∂(stdN (Fin N))) /
    (stdN (Fin N)).real {z | bin (U.mulVec z) = bin (U.mulVec y)}| ∂(stdN (Fin N))

/-- **Finitely many values.** The error of the partition is at most the mean conditional covariance given all data and the distance of the densities to
step functions. -/
theorem split_bound (hW : ∀ σ, 0 < W σ) (U : Matrix (Fin r) (Fin N) ℝ) (hU : U * U.transpose = 1) (bin : (Fin r → ℝ) → Fin q)
    (hbin : Measurable bin) (F G : Row V → ℝ) (M : ℝ) (hF : ∀ σ, |F σ| ≤ M) (hG : ∀ σ, |G σ| ≤ M) :
    |meanW W (fun σ => F σ * G σ) - ∑ x, meanW W (fun σ => F σ * binProb s α U bin x σ) *
        meanW W (fun σ => G σ * binProb s α U bin x σ) / meanW W (binProb s α U bin x)| ≤
      obsMean (prec s α) W (fun y => |covW (tiltW y W) F G|) +
        M * (stepErr U bin (dens W s α F) + M * stepErr U bin (dens W s α fun _ => 1)) := by
  classical
  have h0 : ∀ σ, 0 ≤ W σ := fun σ => (hW σ).le
  have hz : 0 < ∑ σ, W σ := by simpa only [pinW_empty] using pinW_sum_pos hW ∅ fun _ => true
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF fun _ => true)
  let ν := stdN (Fin N)
  let b : (Fin N → ℝ) → Fin q := fun y => bin (U.mulVec y)
  have hb : Measurable b := hbin.comp (measurable_mulVec U)
  let I : (Row V → ℝ) → Fin q → ℝ := fun F x => meanW W fun σ => F σ * binProb s α U bin x σ
  let p : (Fin N → ℝ) → ℝ := dens W s α fun _ => 1
  let mm : (Row V → ℝ) → (Fin N → ℝ) → ℝ := fun F y => meanW (tiltW (dataField s α y) W) F
  let m₀ : Fin q → ℝ := fun x => I F x / I (fun _ => 1) x
  have hp : ∀ y, 0 < p y := dens_one_pos s α hW
  have hpI : Integrable p ν := integrable_dens W s α _
  have hmm : ∀ F, Measurable (mm F) := fun F =>
    (continuous_mean_tilt h0 F).measurable.comp (measurable_dataField s α)
  have hmb : ∀ F, (∀ σ, |F σ| ≤ M) → ∀ y, |mm F y| ≤ M := fun F hF y => abs_meanW_le_const (tiltW_nonneg h0 _) hM hF
  have hI : ∀ F x, ∫ y in {y | b y = x}, dens W s α F y ∂ν = I F x := fun F x => bin_integral s α U hU bin hbin x F
  have hbs : ∀ x, MeasurableSet {y | b y = x} := fun x => hb (MeasurableSet.singleton x)
  have hI1 : ∀ x, 0 ≤ I (fun _ => 1) x := fun x => by
    rw [← hI]; exact setIntegral_nonneg (hbs x) fun y _ => (hp y).le
  have hm₀ : ∀ x, |m₀ x| ≤ M := by
    intro x
    have h1 : |I F x| ≤ M * I (fun _ => 1) x := by
      rw [← hI, ← hI, ← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_dens W s α F).integrableOn.abs
        (hpI.integrableOn.const_mul M) fun y => abs_dens_le s α h0 F M hF y)
    simp only [m₀, abs_div, abs_of_nonneg (hI1 x)]
    exact div_le_of_le_mul₀ (hI1 x) hM h1
  -- the bins that are null sets
  have hnull : ∀ x, I (fun _ => 1) x = 0 → ν.real {y | b y = x} = 0 := by
    intro x hx
    rw [← hI] at hx
    have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y => (hp y).le) hpI.integrableOn).1 hx
    have h2 : ν {y | b y = x} = 0 := by
      have h3 := ae_iff.1 h1
      have h4 : {y | ¬ dens W s α (fun _ => 1) y = (0 : (Fin N → ℝ) → ℝ) y} = Set.univ :=
        Set.eq_univ_of_forall fun y => (hp y).ne'
      rw [h4, Measure.restrict_apply_univ] at h3
      exact h3
    rw [measureReal_def, h2, ENNReal.toReal_zero]
  -- the splitting
  have e1 : meanW W (fun σ => F σ * G σ) = ∫ y, p y * mm (fun σ => F σ * G σ) y ∂ν := by
    rw [← integral_dens W s α]
    exact integral_congr_ae (Eventually.of_forall fun y => dens_eq s α h0 hz _ y)
  have hint : ∀ χ : (Fin N → ℝ) → ℝ, Measurable χ → ∀ C, (∀ y, |χ y| ≤ C) → Integrable (fun y => p y * χ y) ν := by
    intro χ hχ C hC
    exact hpI.mul_bdd hχ.aestronglyMeasurable (Eventually.of_forall fun y => hC y)
  have e2 : ∑ x, I F x * I G x / I (fun _ => 1) x = ∫ y, p y * (m₀ (b y) * mm G y) ∂ν := by
    have h1 : ∀ y, p y * (m₀ (b y) * mm G y) = ∑ x, m₀ x * Set.indicator {y | b y = x} (dens W s α G) y := by
      intro y
      rw [Finset.sum_eq_single (b y)]
      · rw [Set.indicator_of_mem (by rfl), dens_eq s α h0 hz G y]; ring
      · intro x _ hx
        have hx' : y ∉ {y | b y = x} := fun h => hx (Eq.symm h)
        rw [Set.indicator_of_notMem hx', mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [h1]
    rw [integral_finset_sum _ fun x _ => ((integrable_dens W s α G).indicator (hbs x)).const_mul _]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, integral_indicator (hbs x), hI]
    simp only [m₀]
    ring
  have e3 : ∀ x, meanW W (binProb s α U bin x) = I (fun _ => 1) x := fun x => by simp only [I, one_mul]
  simp only [e3]
  change |_ - ∑ x, I F x * I G x / I (fun _ => 1) x| ≤ _
  rw [e1, e2]
  have hFG : ∀ σ, |F σ * G σ| ≤ M * M := fun σ => by
    rw [abs_mul]; exact mul_le_mul (hF σ) (hG σ) (abs_nonneg _) hM
  have hcovm : Measurable fun y : V → ℝ => covW (tiltW y W) F G := by
    unfold covW
    exact ((continuous_mean_tilt h0 _).sub ((continuous_mean_tilt h0 _).mul (continuous_mean_tilt h0 _))).measurable
  have hcovb : ∀ y : V → ℝ, |covW (tiltW y W) F G| ≤ 2 * (M * M) := fun y => abs_covW_le (tiltW_nonneg h0 y) hM hM hF hG
  have hsm : Measurable fun y => m₀ (b y) := (measurable_of_finite m₀).comp hb
  have i1 : Integrable (fun y => p y * covW (tiltW (dataField s α y) W) F G) ν :=
    hint _ (hcovm.comp (measurable_dataField s α)) _ fun y => hcovb _
  have i2 : Integrable (fun y => p y * ((mm F y - m₀ (b y)) * mm G y)) ν :=
    hint _ (((hmm F).sub hsm).mul (hmm G)) ((M + M) * M) fun y => by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hmb F hF y) (hm₀ _))) (hmb G hG y) (abs_nonneg _) (by positivity)
  have e4 : ∫ y, p y * mm (fun σ => F σ * G σ) y ∂ν - ∫ y, p y * (m₀ (b y) * mm G y) ∂ν =
      ∫ y, p y * covW (tiltW (dataField s α y) W) F G ∂ν + ∫ y, p y * ((mm F y - m₀ (b y)) * mm G y) ∂ν := by
    have i3 : Integrable (fun y => p y * mm (fun σ => F σ * G σ) y) ν := hint _ (hmm _) (M * M) fun y =>
      abs_meanW_le_const (tiltW_nonneg h0 _) (by positivity) hFG
    have i4 : Integrable (fun y => p y * (m₀ (b y) * mm G y)) ν :=
      hint (fun y => m₀ (b y) * mm G y) (hsm.mul (hmm G)) (M * M) fun y => by
        rw [abs_mul]; exact mul_le_mul (hm₀ _) (hmb G hG y) (abs_nonneg _) hM
    rw [← integral_add i1 i2, ← integral_sub i3 i4]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change p y * mm (fun σ => F σ * G σ) y - p y * (m₀ (b y) * mm G y) =
      p y * (mm (fun σ => F σ * G σ) y - mm F y * mm G y) + p y * ((mm F y - m₀ (b y)) * mm G y)
    ring
  rw [e4]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← obsMean_data s α (fun y => |covW (tiltW y W) F G|) (continuous_abs.measurable.comp hcovm) (2 * (M * M)) fun y => by
      rw [abs_abs]; exact hcovb y]
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
    change |p y * _| = _
    rw [abs_mul, abs_of_pos (hp y)]
    simp only [p, dens, mul_one]
  · -- the second term
    let avF : (Row V → ℝ) → Fin q → ℝ := fun F x => I F x / ν.real {y | b y = x}
    have herr : ∀ F, stepErr U bin (dens W s α F) = ∫ y, |dens W s α F y - avF F (b y)| ∂ν := by
      intro F
      unfold stepErr
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change |_ - (∫ z in {z | b z = b y}, dens W s α F z ∂ν) / _| = _
      rw [hI]
    have hid : ∀ y, p y * (mm F y - m₀ (b y)) = (dens W s α F y - avF F (b y)) - m₀ (b y) * (p y - avF (fun _ => 1) (b y)) := by
      intro y
      have h1 : avF F (b y) = m₀ (b y) * avF (fun _ => 1) (b y) := by
        by_cases hx : I (fun _ => 1) (b y) = 0
        · simp only [avF, hnull _ hx, div_zero, mul_zero]
        · simp only [avF, m₀]; field_simp
      rw [h1, dens_eq s α h0 hz F y]
      change p y * _ = p y * mm F y - _ - _
      ring
    have jb : ∀ c : Fin q → ℝ, Integrable (fun y => c (b y)) ν := fun c =>
      Integrable.of_bound ((measurable_of_finite c).comp hb).aestronglyMeasurable (∑ x, |c x|)
        (Eventually.of_forall fun y => Finset.single_le_sum (f := fun x => |c x|) (fun x _ => abs_nonneg _)
          (Finset.mem_univ (b y)))
    have jA : ∀ F, Integrable (fun y => |dens W s α F y - avF F (b y)|) ν := fun F =>
      ((integrable_dens W s α F).sub (jb (avF F))).abs
    rw [herr, herr, ← integral_const_mul M (fun y => |dens W s α (fun _ => 1) y - avF (fun _ => 1) (b y)|),
      ← integral_add (jA F) ((jA _).const_mul M), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono i2.abs
      (((jA F).add ((jA _).const_mul M)).const_mul M) fun y => ?_)
    change |p y * ((mm F y - m₀ (b y)) * mm G y)| ≤ M * (|dens W s α F y - avF F (b y)| +
      M * |dens W s α (fun _ => 1) y - avF (fun _ => 1) (b y)|)
    rw [← mul_assoc, abs_mul, hid, mul_comm M]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl ?_)) (hmb G hG y) (abs_nonneg _) (by positivity)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hm₀ _) (abs_nonneg _)

end

end ReadingsAux
end IsingCompleteness
