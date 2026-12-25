-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.StepErr
public import IsingCompleteness.Proofs.Readings.Package

/-!
# The bound in a finite volume, from the screening, the moments and the residual
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

/-- What `exists_bins` says about a partition. -/
def GoodBins (r q : ℕ) (K ε : ℝ) (bin : (Fin r → ℝ) → Fin q) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : Ω → Fin r → ℝ), Measurable φ →
    (∃ M, ∀ ω i, |φ ω i| ≤ M) → ∫ ω, ∫ ω', Real.exp (2 * ∑ i, φ ω i * φ ω' i) ∂μ ∂μ ≤ K →
    ∀ f : Ω → ℝ, MemLp f 2 μ → ∫ ω, f ω ^ 2 ∂μ ≤ 1 →
      ∫ y, |dataDensity μ φ f y - (∫ z in bin ⁻¹' {bin y}, dataDensity μ φ f z ∂(noise r)) /
        (noise r).real (bin ⁻¹' {bin y})| ∂(noise r) ≤ ε

/-- The error of the finite partition, for the exponential moments `Am` and the residual `η`. -/
noncomputable def binError (Am η ε₁ : ℝ) : ℝ :=
  ε₁ + 2 * Real.sqrt (Real.sqrt (Real.sqrt η * Real.sqrt (2 * Real.exp (2 * (12 ^ 2 * Am)))))

section
variable {V : Type} [Fintype V] [DecidableEq V] {N r q : ℕ}

/-- **The bound in a finite volume.** -/
theorem core {W : Row V → ℝ} (hW : ∀ σ, 0 < W σ) (s : Fin N → V) (α : Fin N → ℝ) (U : Matrix (Fin r) (Fin N) ℝ)
    (hU : U * U.transpose = 1) (bin : (Fin r → ℝ) → Fin q) (hbin : Measurable bin) (Am η ε₁ : ℝ)
    (hgood : GoodBins r q (2 * Real.exp (2 * (2 ^ 2 * Am))) ε₁ bin)
    (hmom : ∀ j : ℕ, 1 ≤ j → mean2 W (fun σ τ => dot2 (sig s α) σ τ ^ (2 * j)) ≤ (Am * ((2 * j : ℕ) : ℝ)) ^ j)
    (hres : mean2 W (fun σ τ => (dot2 (sig s α) σ τ - dot2 (fun σ => U.mulVec (sig s α σ)) σ τ) ^ 2) ≤ η)
    (F G : Row V → ℝ) (M : ℝ) (hM : 1 ≤ M) (hF : ∀ σ, |F σ| ≤ M) (hG : ∀ σ, |G σ| ≤ M) (κ : ℝ)
    (hκ : obsMean (prec s α) W (fun y => |covW (tiltW y W) F G|) ≤ κ) :
    |meanW W (fun σ => F σ * G σ) - ∑ x, meanW W (fun σ => F σ * binProb s α U bin x σ) *
        meanW W (fun σ => G σ * binProb s α U bin x σ) / meanW W (binProb s α U bin x)| ≤
      κ + 2 * M ^ 2 * binError Am η ε₁ := by
  have h0 : ∀ σ, 0 ≤ W σ := fun σ => (hW σ).le
  have hz : 0 < ∑ σ, W σ := by simpa only [pinW_empty] using pinW_sum_pos hW ∅ fun _ => true
  have hM0 : 0 < M := one_pos.trans_le hM
  set ψ : Row V → Fin r → ℝ := fun σ => U.mulVec (sig s α σ) with hψ
  have hmom' : ∀ j : ℕ, 1 ≤ j → mean2 W (fun σ τ => dot2 ψ σ τ ^ (2 * j)) ≤ (Am * ((2 * j : ℕ) : ℝ)) ^ j :=
    fun j hj => (mean2_proj_pow W (sig s α) U hU (2 * j)).trans (hmom j hj)
  have h2 : mean2 W (fun σ τ => Real.exp (2 * dot2 ψ σ τ)) ≤ 2 * Real.exp (2 * (2 ^ 2 * Am)) :=
    (mean2_mono h0 fun σ τ => Real.exp_le_exp.2 (by linarith [le_abs_self (dot2 ψ σ τ)])).trans
      (mean2_exp_le h0 hz (dot2 ψ) Am hmom' 2)
  have h3 := mean2_exp_diff h0 (dot2 (sig s α)) (dot2 ψ) _ (mean2_exp_le h0 hz (dot2 (sig s α)) Am hmom 12)
    (mean2_exp_le h0 hz (dot2 ψ) Am hmom' 12)
  have h4 : mean2 W (fun σ τ => (Real.exp (dot2 (sig s α) σ τ) - Real.exp (dot2 ψ σ τ)) ^ 2) ≤
      Real.sqrt η * Real.sqrt (2 * Real.exp (2 * (12 ^ 2 * Am))) :=
    h3.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hres) (Real.sqrt_nonneg _))
  have h5 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h4)
  have step : ∀ (F : Row V → ℝ) (M : ℝ), 0 < M → (∀ σ, |F σ| ≤ M) →
      stepErr U bin (dens W s α F) ≤ M * binError Am η ε₁ := by
    intro F M hM hF
    refine (stepErr_le hW s α U hU bin hbin _ ε₁ hgood h2 F M hM hF).trans ?_
    unfold binError
    have := mul_le_mul_of_nonneg_left h5 hM.le
    linarith
  refine (split_bound s α hW U hU bin hbin F G M hF hG).trans (add_le_add hκ ?_)
  have e1 := step F M hM0 hF
  have e2 := step (fun _ => 1) 1 one_pos fun _ => by simp
  have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 (mul_le_mul_of_nonneg_left e2 hM0.le)) hM0.le
  refine e3.trans_eq ?_
  ring

/-! ### Replacement of a function by its conditional mean on a separating layer -/

theorem markov (J : V → V → ℝ) (h : V → ℝ) (P : Finset V) (C : V → Prop) [DecidablePred C]
    (hJ : ∀ x y, x ∉ P → y ∉ P → C x → ¬ C y → J x y = 0 ∧ J y x = 0) (F H : Row V → ℝ)
    (hF : ∀ σ τ : Row V, (∀ x, C x ∨ x ∈ P → σ x = τ x) → F σ = F τ)
    (hH : ∀ σ τ : Row V, (∀ x, ¬ C x ∨ x ∈ P → σ x = τ x) → H σ = H τ) :
    meanW (isingWeight J h) (fun σ => F σ * H σ) =
      meanW (isingWeight J h) fun σ => cmean P (isingWeight J h) F σ * H σ := by
  have h0 : ∀ σ, 0 ≤ isingWeight J h σ := fun σ => (ising_pos J h σ).le
  rw [← tower' _ (fun σ => F σ * H σ) h0 P,
    ← mean_mul_cmean (P := P) _ (cmean P (isingWeight J h) F) H h0 fun σ τ hστ => cmean_congr P _ F hστ]
  congr 1
  funext σ
  exact sep_mean J h P σ C hJ F H hF hH

/-- The mean conditional covariance of two likelihood ratios is small if the extremal functions are screened. -/
theorem screen_lik (J : V → V → ℝ) (hsymm : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (τ : V → ℝ)
    (I A I' B' : Finset V) (K : ℝ)
    (hlo : ∀ a σ, Real.exp (-K) ≤ lik I A (isingWeight J 0) a σ) (hhi : ∀ a σ, lik I A (isingWeight J 0) a σ ≤ Real.exp K)
    (hlo' : ∀ a σ, Real.exp (-K) ≤ lik I' B' (isingWeight J 0) a σ)
    (hhi' : ∀ a σ, lik I' B' (isingWeight J 0) a σ ≤ Real.exp K)
    {m : ℕ} (B D : Fin m → Finset V) (hBD : ∀ i, B i ⊆ D i) (κ : ℝ)
    (hosc : ∀ i, ∀ P : Finset V, Disjoint (D i) P → ∀ η : Row V, obsMean τ (pinW P η (isingWeight J 0))
      (fun y => oscW (B i) (tiltW y (pinW P η (isingWeight J 0))) (extr I A (isingWeight J 0))) ≤ κ)
    (hsep : ∀ (y : V → ℝ) (η : Row V), covW (pinW (Finset.univ.biUnion B) η (tiltW y (isingWeight J 0)))
      (extr I A (isingWeight J 0)) (extr I' B' (isingWeight J 0)) = 0) (a b : Row V) :
    obsMean τ (isingWeight J 0) (fun y => |covW (tiltW y (isingWeight J 0)) (lik I A (isingWeight J 0) a)
      (lik I' B' (isingWeight J 0) b)|) ≤ Real.exp (2 * K) ^ 2 * (m * (Real.exp K * κ)) := by
  have hW := ising_pos J 0
  set W := isingWeight J 0 with hWd
  have h0 : ∀ σ, 0 ≤ W σ := fun σ => (hW σ).le
  have b1 := abs_extr_le I A W K hlo hhi
  have b2 := abs_extr_le I' B' W K hlo' hhi'
  have habs : ∀ (P A : Finset V), (∀ a σ, Real.exp (-K) ≤ lik P A W a σ) → (∀ a σ, lik P A W a σ ≤ Real.exp K) →
      ∀ a σ, |lik P A W a σ| ≤ Real.exp K := fun P A h1 h2 a σ => by
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans (h1 a σ))]; exact h2 a σ
  have hK := (Real.exp_pos K).le
  have hscr := screen J hsymm hJ 0 τ (extr I A W) (extr I' B' W) (extr_mono J hJ 0 I A K hlo hhi) _ _ b1 b2 B D hBD κ hosc hsep
  have hc : ∀ F G : Row V → ℝ, Continuous fun y : V → ℝ => |covW (tiltW y W) F G| := fun F G => by
    have := continuous_cov_pin h0 ∅ (fun _ => true) F G
    simp only [pinW_empty] at this
    exact this.abs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hscr (sq_nonneg _))
  rw [← obsMean_const_mul]
  refine obsMean_mono h0 τ (hc _ _).measurable ((hc _ _).measurable.const_mul _)
    ((1 + Real.exp (2 * K) ^ 2) * (2 * (Real.exp K * Real.exp K))) (fun y => ?_) (fun y => ?_) fun y => ?_
  · rw [abs_abs]
    refine (abs_covW_le (tiltW_nonneg h0 y) hK hK (habs _ _ hlo hhi a) (habs _ _ hlo' hhi' b)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg (Real.exp (2 * K))])
  · rw [abs_mul, abs_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (by linarith [sq_nonneg (Real.exp (2 * K))]) (abs_covW_le (tiltW_nonneg h0 y) hK hK b1 b2)
      (abs_nonneg _) (by positivity)
  · have := cov_compare J hsymm hJ (0 + y) (Real.exp (2 * K)) _ _ _ _
      (fun σ σ' hσ => lik_step J hJ 0 I A K hlo hhi a hσ) (fun σ σ' hσ => lik_step J hJ 0 I' B' K hlo' hhi' b hσ)
    rw [← tiltW_ising] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))

end

end ReadingsAux
end IsingCompleteness
