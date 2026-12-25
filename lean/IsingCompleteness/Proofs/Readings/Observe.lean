-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Gauss

/-!
# Noisy observations of spins: Bayes' rule, the exchange of pins and observations, and data with several readings per site
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory Filter ProbabilityTheory

section
variable {V : Type} [Fintype V] [DecidableEq V]

theorem meanW_integral {κ : Type} [Fintype κ] (W : Row V → ℝ) (g : Row V → (κ → ℝ) → ℝ)
    (hg : ∀ σ, Integrable (g σ) (stdN κ)) :
    meanW W (fun σ => ∫ z, g σ z ∂(stdN κ)) = ∫ z, meanW W (fun σ => g σ z) ∂(stdN κ) := by
  unfold meanW
  rw [integral_div, integral_finset_sum _ fun σ _ => (hg σ).const_mul _]
  simp only [integral_const_mul]

/-- The field that the data give to the spins. -/
noncomputable def obsField (τ : V → ℝ) (z : V → ℝ) : V → ℝ := fun x => Real.sqrt (τ x) * z x

theorem measurable_obsField (τ : V → ℝ) : Measurable (obsField τ) :=
  measurable_pi_iff.2 fun x => measurable_const.mul (measurable_pi_apply x)

/-- The signal of the spins at the precision `τ`. -/
noncomputable def obsSig (τ : V → ℝ) (σ : Row V) : V → ℝ := fun x => Real.sqrt (τ x) * spin (σ x)

theorem obsMean_eq (τ : V → ℝ) (W : Row V → ℝ) (φ : (V → ℝ) → ℝ) (hφ : Measurable φ) :
    obsMean τ W φ = meanW W fun σ => ∫ z, shiftD (obsSig τ σ) z * φ (obsField τ z) ∂(stdN V) := by
  unfold obsMean
  congr 1
  funext σ
  exact integral_shift (obsSig τ σ) (fun z => φ (obsField τ z)) (hφ.comp (measurable_obsField τ))

theorem shiftD_spin (τ : V → ℝ) (σ : Row V) (z : V → ℝ) :
    shiftD (obsSig τ σ) z = Real.exp (-(∑ x, Real.sqrt (τ x) ^ 2) / 2) * Real.exp (∑ x, obsField τ z x * spin (σ x)) := by
  rw [shiftD_eq, ← Real.exp_add]
  congr 1
  have : ∀ x, (Real.sqrt (τ x) * spin (σ x)) ^ 2 = Real.sqrt (τ x) ^ 2 := fun x => by
    rw [mul_pow, sq (spin _), spin_mul_spin_self, mul_one]
  simp only [obsField, obsSig, this]
  rw [show ∀ a b : ℝ, a - b / 2 = -b / 2 + a from fun a b => by ring]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Bayes' rule at one value of the data, for a density of the form `c(z) e^{⟨h(z), σ⟩}`. -/
theorem bayes_point {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) (D : Row V → ℝ) (c : ℝ) (h : V → ℝ)
    (hD : ∀ σ, D σ = c * Real.exp (∑ x, h x * spin (σ x))) (F : Row V → ℝ) :
    meanW W (fun σ => D σ * F σ) = meanW W D * meanW (tiltW h W) F := by
  have h1 : ∀ G : Row V → ℝ, ∑ σ, W σ * (D σ * G σ) = c * ∑ σ, tiltW h W σ * G σ := by
    intro G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hD]
    unfold tiltW
    ring
  have h2 := h1 F
  have h3 := h1 fun _ => 1
  simp only [mul_one] at h3
  have hp := tiltW_sum_pos h₀ hz h
  unfold meanW
  rw [h2, h3]
  field_simp

/-- **Bayes' rule**: the law of the spins given the data `y` is the law in the additional field `y`. -/
theorem bayes {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) (τ : V → ℝ) (H : (V → ℝ) → Row V → ℝ)
    (hH : ∀ σ, Measurable fun y => H y σ) (M : ℝ) (hM : ∀ y σ, |H y σ| ≤ M) :
    obsMean τ W (fun y => meanW (tiltW y W) (H y)) =
      meanW W fun σ => ∫ z, shiftD (obsSig τ σ) z * H (obsField τ z) σ ∂(stdN V) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 fun _ => true)
  have hm : Measurable fun y : V → ℝ => meanW (tiltW y W) (H y) := by
    unfold meanW tiltW
    refine Measurable.div (Finset.measurable_sum _ fun σ _ => Measurable.mul ?_ (hH σ))
      (Finset.measurable_sum _ fun σ _ => ?_) <;> fun_prop
  rw [obsMean_eq τ W _ hm, meanW_integral, meanW_integral]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change meanW W (fun σ => shiftD (obsSig τ σ) z * meanW (tiltW (obsField τ z) W) (H (obsField τ z))) = _
    rw [meanW_mul_const]
    exact (bayes_point h₀ hz (fun σ => shiftD (obsSig τ σ) z) _ (obsField τ z) (fun σ => shiftD_spin τ σ z) _).symm
  · exact fun σ => integrable_shiftD_mul _ _ ((hH σ).comp (measurable_obsField τ)) M fun z => hM _ _
  · exact fun σ => integrable_shiftD_mul _ _ (hm.comp (measurable_obsField τ)) M fun z =>
      abs_meanW_le_const (tiltW_nonneg h₀ _) hM0 (hM _)

/-- Pins and observations can be revealed in both orders. -/
theorem obs_exchange {W : Row V → ℝ} (hW : ∀ σ, 0 < W σ) (τ : V → ℝ) (P : Finset V) (H : (V → ℝ) → Row V → ℝ)
    (hP : ∀ y σ σ', AgreeOn P σ σ' → H y σ = H y σ')
    (hH : ∀ σ, Measurable fun y => H y σ) (M : ℝ) (hM : ∀ y σ, |H y σ| ≤ M) :
    obsMean τ W (fun y => meanW (tiltW y W) (H y)) = meanW W fun η => obsMean τ (pinW P η W) fun y => H y η := by
  have h₀ : ∀ σ, 0 ≤ W σ := fun σ => (hW σ).le
  have hz : 0 < ∑ σ, W σ := by simpa only [pinW_empty] using pinW_sum_pos hW ∅ fun _ => true
  rw [bayes h₀ hz τ H hH M hM, ← tower W _ h₀ P]
  congr 1
  funext η
  rw [obsMean_eq τ _ _ (hH η)]
  refine meanW_congr fun σ hσ => ?_
  have := agree_of_pinW_ne hσ
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change shiftD _ z * H (obsField τ z) σ = shiftD _ z * H (obsField τ z) η
    rw [hP _ _ _ this])

theorem obsMean_mono {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (τ : V → ℝ) {φ ψ : (V → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) (M : ℝ) (hφM : ∀ y, |φ y| ≤ M) (hψM : ∀ y, |ψ y| ≤ M) (h : ∀ y, φ y ≤ ψ y) :
    obsMean τ W φ ≤ obsMean τ W ψ := by
  rw [obsMean_eq τ W φ hφ, obsMean_eq τ W ψ hψ]
  refine meanW_mono h₀ fun σ => integral_mono
    (integrable_shiftD_mul _ _ (hφ.comp (measurable_obsField τ)) M fun z => hφM _)
    (integrable_shiftD_mul _ _ (hψ.comp (measurable_obsField τ)) M fun z => hψM _) fun z => ?_
  exact mul_le_mul_of_nonneg_left (h _) (shiftD_pos _ _).le

theorem obsMean_add {W : Row V → ℝ} (τ : V → ℝ) {φ ψ : (V → ℝ) → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) (M : ℝ) (hφM : ∀ y, |φ y| ≤ M) (hψM : ∀ y, |ψ y| ≤ M) :
    obsMean τ W (fun y => φ y + ψ y) = obsMean τ W φ + obsMean τ W ψ := by
  rw [obsMean_eq τ W φ hφ, obsMean_eq τ W ψ hψ, obsMean_eq τ W (fun y => φ y + ψ y) (hφ.add hψ), ← meanW_add]
  congr 1
  funext σ
  refine Eq.trans ?_ (integral_add (integrable_shiftD_mul _ _ (hφ.comp (measurable_obsField τ)) M fun z => hφM _)
    (integrable_shiftD_mul _ _ (hψ.comp (measurable_obsField τ)) M fun z => hψM _))
  exact integral_congr_ae (Eventually.of_forall fun z => mul_add _ _ _)

theorem obsMean_const_mul {W : Row V → ℝ} (τ : V → ℝ) (φ : (V → ℝ) → ℝ) (c : ℝ) :
    obsMean τ W (fun y => c * φ y) = c * obsMean τ W φ := by
  unfold obsMean
  rw [← meanW_const_mul]
  congr 1
  funext σ
  exact integral_const_mul _ _

/-! ### The law as a measure -/

/-- The law with the weights `W` as a measure on rows. -/
noncomputable def lawM (W : Row V → ℝ) : Measure (Row V) :=
  ∑ σ, ENNReal.ofReal (W σ / ∑ ρ, W ρ) • Measure.dirac σ

theorem integral_lawM {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (F : Row V → ℝ) : ∫ σ, F σ ∂(lawM W) = meanW W F := by
  unfold lawM
  rw [integral_finset_sum_measure]
  · unfold meanW
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (div_nonneg (h₀ σ) (Finset.sum_nonneg fun σ _ => h₀ σ)), smul_eq_mul]
    ring
  · exact fun σ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem lawM_prob {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) : IsProbabilityMeasure (lawM W) := by
  constructor
  unfold lawM
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => div_nonneg (h₀ σ) hz.le, ← Finset.sum_div, div_self hz.ne',
    ENNReal.ofReal_one]

theorem dataDensity_lawM {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) {N : ℕ} (φ : Row V → Fin N → ℝ) (F : Row V → ℝ)
    (y : Fin N → ℝ) : dataDensity (lawM W) φ F y = meanW W fun σ => shiftD (φ σ) y * F σ := by
  unfold dataDensity
  rw [integral_lawM h₀]
  congr 1
  funext σ
  rw [shiftD_eq, mul_comm]

/-! ### Several readings per site -/

variable {N : ℕ}

/-- The signal of the readings: the reading `p` observes the spin at `s p` with the amplitude `α p`. -/
noncomputable def sig (s : Fin N → V) (α : Fin N → ℝ) (σ : Row V) (p : Fin N) : ℝ := α p * spin (σ (s p))

/-- The field that the data give to the spins. -/
noncomputable def dataField (s : Fin N → V) (α : Fin N → ℝ) (y : Fin N → ℝ) (x : V) : ℝ :=
  ∑ p, if s p = x then α p * y p else 0

/-- The precision at a site. -/
noncomputable def prec (s : Fin N → V) (α : Fin N → ℝ) (x : V) : ℝ := ∑ p, if s p = x then α p ^ 2 else 0

theorem prec_nonneg (s : Fin N → V) (α : Fin N → ℝ) (x : V) : 0 ≤ prec s α x :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> positivity

theorem sum_dataField (s : Fin N → V) (α y : Fin N → ℝ) (σ : Row V) :
    ∑ x, dataField s α y x * spin (σ x) = ∑ p, sig s α σ p * y p := by
  unfold dataField sig
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem shiftD_sig (s : Fin N → V) (α y : Fin N → ℝ) (σ : Row V) :
    shiftD (sig s α σ) y = Real.exp (-(∑ p, α p ^ 2) / 2) * Real.exp (∑ x, dataField s α y x * spin (σ x)) := by
  rw [shiftD_eq, ← Real.exp_add, sum_dataField]
  congr 1
  have : ∀ p, sig s α σ p ^ 2 = α p ^ 2 := fun p => by
    unfold sig; rw [mul_pow, sq (spin _), spin_mul_spin_self, mul_one]
  simp only [this]
  ring

/-- The density of the data weighted by `F` is the density of the data times the conditional mean of `F`. -/
theorem density_eq {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) (s : Fin N → V) (α y : Fin N → ℝ)
    (F : Row V → ℝ) :
    meanW W (fun σ => shiftD (sig s α σ) y * F σ) =
      meanW W (fun σ => shiftD (sig s α σ) y) * meanW (tiltW (dataField s α y) W) F :=
  bayes_point h₀ hz _ _ _ (fun σ => shiftD_sig s α y σ) F

theorem measurable_dataField (s : Fin N → V) (α : Fin N → ℝ) : Measurable (dataField s α) := by
  refine measurable_pi_iff.2 fun x => Finset.measurable_sum _ fun p _ => ?_
  split_ifs
  · exact measurable_const.mul (measurable_pi_apply p)
  · exact measurable_const

/-- The data with several readings per site are an observation of every spin at the precision `prec`. -/
theorem obsMean_data {W : Row V → ℝ} (s : Fin N → V) (α : Fin N → ℝ) (Ψ : (V → ℝ) → ℝ) (hΨ : Measurable Ψ) (M : ℝ)
    (hM : ∀ y, |Ψ y| ≤ M) :
    ∫ y, meanW W (fun σ => shiftD (sig s α σ) y) * Ψ (dataField s α y) ∂(stdN (Fin N)) =
      obsMean (prec s α) W Ψ := by
  have hm := hΨ.comp (measurable_dataField s α)
  have h1 : ∀ y, meanW W (fun σ => shiftD (sig s α σ) y) * Ψ (dataField s α y) =
      meanW W fun σ => shiftD (sig s α σ) y * Ψ (dataField s α y) := fun y => (meanW_mul_const _ _ _).symm
  simp only [h1]
  rw [← meanW_integral W (fun σ y => shiftD (sig s α σ) y * Ψ (dataField s α y)) fun σ =>
    integrable_shiftD_mul _ _ hm M fun z => hM _]
  unfold obsMean
  congr 1
  funext σ
  rw [← integral_shift (sig s α σ) (fun y => Ψ (dataField s α y)) hm]
  let A : Matrix V (Fin N) ℝ := Matrix.of fun x p => if s p = x then α p else 0
  let D : Matrix V V ℝ := Matrix.diagonal fun x => Real.sqrt (prec s α x)
  have hAD : A * A.transpose = D * D.transpose := by
    dsimp only [D]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext x x'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A,
      Matrix.of_apply, Matrix.diagonal_apply, Real.mul_self_sqrt (prec_nonneg s α x)]
    split_ifs with hx
    · subst hx
      unfold prec
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    · refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h : s p = x
      · rw [ite_eq_right fun h' => hx (h.symm.trans h'), mul_zero]
      · rw [ite_eq_right h, zero_mul]
  let G : (V → ℝ) → ℝ := fun u => Ψ fun x => prec s α x * spin (σ x) + u x
  have hG : Measurable G := hΨ.comp (measurable_pi_iff.2 fun x => measurable_const.add (measurable_pi_apply x))
  have e1 : ∀ n : Fin N → ℝ, Ψ (dataField s α fun p => sig s α σ p + n p) = G (A.mulVec n) := by
    intro n
    refine congrArg Ψ (funext fun x => ?_)
    simp only [dataField, prec, A, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold sig
    split_ifs with h
    · rw [h]; ring
    · ring
  have e2 : ∀ n : V → ℝ, Ψ (fun x => Real.sqrt (prec s α x) * (Real.sqrt (prec s α x) * spin (σ x) + n x)) =
      G (D.mulVec n) := by
    intro n
    refine congrArg Ψ (funext fun x => ?_)
    simp only [D, Matrix.mulVec_diagonal]
    rw [mul_add, ← mul_assoc, Real.mul_self_sqrt (prec_nonneg s α x)]
  simp only [e1]
  change _ = ∫ n, Ψ (fun x => Real.sqrt (prec s α x) * (Real.sqrt (prec s α x) * spin (σ x) + n x)) ∂(stdN V)
  simp only [e2]
  rw [← integral_map (φ := fun n => A.mulVec n) (measurable_mulVec A).aemeasurable hG.aestronglyMeasurable,
    ← integral_map (φ := fun n => D.mulVec n) (measurable_mulVec D).aemeasurable hG.aestronglyMeasurable,
    stdN_map_eq A D hAD]

end

end ReadingsAux
end IsingCompleteness
