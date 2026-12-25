-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Association
public import IsingCompleteness.Proofs.Readings.Griffiths

/-!
# Finite laws with pins and fields: means, the tower property, covariances
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open Finset (sum_congr sum_le_sum sum_mul mul_sum sum_comm sum_add_distrib sum_sub_distrib mem_univ)

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Means -/

theorem meanW_add (W F G : Row V → ℝ) : meanW W (fun σ => F σ + G σ) = meanW W F + meanW W G := by
  unfold meanW
  rw [← add_div, ← sum_add_distrib]
  simp only [mul_add]

theorem meanW_sub (W F G : Row V → ℝ) : meanW W (fun σ => F σ - G σ) = meanW W F - meanW W G := by
  unfold meanW
  rw [← sub_div, ← sum_sub_distrib]
  simp only [mul_sub]

theorem meanW_const_mul (W F : Row V → ℝ) (c : ℝ) : meanW W (fun σ => c * F σ) = c * meanW W F := by
  unfold meanW
  rw [← mul_div_assoc, mul_sum]
  exact congrArg (fun u : ℝ => u / _) (sum_congr rfl fun σ _ => by ring)

theorem meanW_mul_const (W F : Row V → ℝ) (c : ℝ) : meanW W (fun σ => F σ * c) = meanW W F * c := by
  simp only [mul_comm _ c]
  exact meanW_const_mul W F c

theorem meanW_sum {ι : Type*} (s : Finset ι) (W : Row V → ℝ) (F : ι → Row V → ℝ) :
    meanW W (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, meanW W (F i) := by
  unfold meanW
  rw [← Finset.sum_div, sum_comm]
  exact congrArg (fun u : ℝ => u / _) (sum_congr rfl fun σ _ => mul_sum _ _ _)

theorem meanW_const {W : Row V → ℝ} (hz : 0 < ∑ σ, W σ) (c : ℝ) : meanW W (fun _ => c) = c := by
  unfold meanW
  rw [← sum_mul, mul_div_cancel_left₀ _ hz.ne']

theorem meanW_mono {W F G : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (h : ∀ σ, F σ ≤ G σ) : meanW W F ≤ meanW W G :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (h₀ σ))
    (Finset.sum_nonneg fun σ _ => h₀ σ)

theorem meanW_congr {W F G : Row V → ℝ} (h : ∀ σ, W σ ≠ 0 → F σ = G σ) : meanW W F = meanW W G := by
  unfold meanW
  refine congrArg (fun u : ℝ => u / _) (sum_congr rfl fun σ _ => ?_)
  by_cases h1 : W σ = 0
  · rw [h1, zero_mul, zero_mul]
  · rw [h σ h1]

theorem meanW_nonneg {W F : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (h : ∀ σ, 0 ≤ F σ) : 0 ≤ meanW W F :=
  div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (h₀ σ) (h σ)) (Finset.sum_nonneg fun σ _ => h₀ σ)

theorem abs_meanW_le {W F : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) : |meanW W F| ≤ meanW W fun σ => |F σ| := by
  unfold meanW
  rw [abs_div, abs_of_nonneg (Finset.sum_nonneg fun σ _ => h₀ σ)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (Finset.sum_nonneg fun σ _ => h₀ σ)
  exact sum_congr rfl fun σ _ => by rw [abs_mul, abs_of_nonneg (h₀ σ)]

theorem abs_meanW_le_const {W F : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ σ, |F σ| ≤ M) :
    |meanW W F| ≤ M := by
  rcases (Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ) => h₀ σ).eq_or_lt with hz | hz
  · unfold meanW; rw [← hz, div_zero, abs_zero]; exact hM
  · exact (abs_meanW_le h₀).trans ((meanW_mono h₀ h).trans_eq (meanW_const hz M))

/-! ### Pins -/

theorem pinW_of_agree (W : Row V → ℝ) {B : Finset V} {ξ σ : Row V} (h : AgreeOn B ξ σ) : pinW B ξ W σ = W σ := by
  unfold pinW; exact ite_eq_left h

theorem pinW_of_not (W : Row V → ℝ) {B : Finset V} {ξ σ : Row V} (h : ¬ AgreeOn B ξ σ) : pinW B ξ W σ = 0 := by
  unfold pinW; exact ite_eq_right h

theorem agree_of_pinW_ne {W : Row V → ℝ} {B : Finset V} {ξ σ : Row V} (h : pinW B ξ W σ ≠ 0) : AgreeOn B ξ σ := by
  by_contra h'; exact h (pinW_of_not W h')

theorem pinW_nonneg {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (B : Finset V) (ξ : Row V) : ∀ σ, 0 ≤ pinW B ξ W σ := by
  intro σ
  by_cases h : AgreeOn B ξ σ
  · rw [pinW_of_agree W h]; exact h₀ σ
  · rw [pinW_of_not W h]

theorem pinW_empty (W : Row V → ℝ) (ξ : Row V) : pinW ∅ ξ W = W :=
  funext fun σ => pinW_of_agree W fun x hx => absurd hx (Finset.notMem_empty x)

theorem pinW_congr (W : Row V → ℝ) {N : Finset V} {σ ρ : Row V} (h : AgreeOn N σ ρ) : pinW N σ W = pinW N ρ W := by
  funext τ
  by_cases k : AgreeOn N ρ τ
  · have k' : AgreeOn N σ τ := fun x hx => (h x hx).trans (k x hx)
    rw [pinW_of_agree W k, pinW_of_agree W k']
  · have k' : ¬ AgreeOn N σ τ := fun k' => k fun x hx => (h x hx).symm.trans (k' x hx)
    rw [pinW_of_not W k, pinW_of_not W k']

theorem pinW_union (W : Row V → ℝ) (B N : Finset V) (ξ : Row V) : pinW B ξ (pinW N ξ W) = pinW (B ∪ N) ξ W := by
  funext σ
  by_cases h : AgreeOn B ξ σ
  · by_cases k : AgreeOn N ξ σ
    · rw [pinW_of_agree _ h, pinW_of_agree _ k, pinW_of_agree]
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      exacts [h x hx, k x hx]
    · rw [pinW_of_agree _ h, pinW_of_not _ k, pinW_of_not]
      exact fun h' => k fun x hx => h' x (Finset.mem_union_right _ hx)
  · rw [pinW_of_not _ h, pinW_of_not]
    exact fun h' => h fun x hx => h' x (Finset.mem_union_left _ hx)

theorem pinW_sum_pos {W : Row V → ℝ} (hW : ∀ σ, 0 < W σ) (B : Finset V) (ξ : Row V) : 0 < ∑ σ, pinW B ξ W σ :=
  Finset.sum_pos' (fun σ _ => pinW_nonneg (fun σ => (hW σ).le) B ξ σ)
    ⟨ξ, mem_univ ξ, by rw [pinW_of_agree W fun x _ => rfl]; exact hW ξ⟩

/-- The tower property. -/
theorem tower (U f : Row V → ℝ) (hU : ∀ σ, 0 ≤ U σ) (N : Finset V) :
    meanW U (fun σ => meanW (pinW N σ U) f) = meanW U f := by
  unfold meanW
  refine congrArg (fun u : ℝ => u / _) ?_
  simp only [Finset.sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  have hr : AgreeOn N ρ ρ := fun x _ => rfl
  have h2 : ∀ σ, U σ * (pinW N σ U ρ * f ρ / ∑ τ, pinW N σ U τ) =
      pinW N ρ U σ * (U ρ * f ρ / ∑ τ, pinW N ρ U τ) := by
    intro σ
    by_cases h : AgreeOn N σ ρ
    · have h' : AgreeOn N ρ σ := fun x hx => (h x hx).symm
      rw [pinW_of_agree U h', pinW_congr U h, pinW_of_agree U hr]
    · have h' : ¬ AgreeOn N ρ σ := fun h' => h fun x hx => (h' x hx).symm
      rw [pinW_of_not U h', pinW_of_not U h, zero_mul, zero_mul, zero_div, mul_zero]
  rw [sum_congr rfl fun σ _ => h2 σ, ← sum_mul]
  by_cases hz : ∑ τ, pinW N ρ U τ = 0
  · have h3 : pinW N ρ U ρ ≤ ∑ τ, pinW N ρ U τ :=
      Finset.single_le_sum (f := fun τ => pinW N ρ U τ) (fun τ _ => pinW_nonneg hU N ρ τ) (mem_univ ρ)
    rw [hz, pinW_of_agree U hr] at h3
    have h4 : U ρ = 0 := le_antisymm h3 (hU ρ)
    rw [hz, h4, zero_mul, zero_mul]
  · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hz]

/-- The conditional mean given the spins on `P`. -/
noncomputable def cmean (P : Finset V) (W F : Row V → ℝ) (σ : Row V) : ℝ := meanW (pinW P σ W) F

theorem cmean_congr (P : Finset V) (W F : Row V → ℝ) {σ τ : Row V} (h : AgreeOn P σ τ) :
    cmean P W F σ = cmean P W F τ := by unfold cmean; rw [pinW_congr W h]

theorem tower' (U f : Row V → ℝ) (hU : ∀ σ, 0 ≤ U σ) (N : Finset V) : meanW U (cmean N U f) = meanW U f :=
  tower U f hU N

/-- A factor that depends on the pinned spins can be taken out. -/
theorem cmean_mul {P : Finset V} (W F G : Row V → ℝ) (hF : ∀ σ τ, AgreeOn P σ τ → F σ = F τ) (σ : Row V) :
    cmean P W (fun ρ => F ρ * G ρ) σ = F σ * cmean P W G σ := by
  unfold cmean
  rw [← meanW_const_mul]
  exact meanW_congr fun ρ hρ => by rw [hF σ ρ (agree_of_pinW_ne hρ)]

theorem mean_mul_cmean {P : Finset V} (W F G : Row V → ℝ) (hW : ∀ σ, 0 ≤ W σ)
    (hF : ∀ σ τ, AgreeOn P σ τ → F σ = F τ) :
    meanW W (fun σ => F σ * cmean P W G σ) = meanW W fun σ => F σ * G σ := by
  rw [← tower' W (fun σ => F σ * G σ) hW P]
  congr 1
  funext σ
  exact (cmean_mul W F G hF σ).symm

/-! ### Covariances -/

/-- The covariance in the law with the weights `W`. -/
noncomputable def covW (W F G : Row V → ℝ) : ℝ := meanW W (fun σ => F σ * G σ) - meanW W F * meanW W G

/-- The covariance is the mean of the conditional covariances and the covariance of the conditional means. -/
theorem covW_reveal (W F G : Row V → ℝ) (hW : ∀ σ, 0 ≤ W σ) (P : Finset V) :
    covW W F G = meanW W (fun σ => covW (pinW P σ W) F G) +
      (meanW W (fun σ => cmean P W F σ * G σ) - meanW W (cmean P W F) * meanW W G) := by
  unfold covW
  rw [meanW_sub, tower W _ hW P, tower' W F hW P]
  have : meanW W (fun σ => meanW (pinW P σ W) F * meanW (pinW P σ W) G) = meanW W fun σ => cmean P W F σ * G σ :=
    mean_mul_cmean W (cmean P W F) G hW fun σ τ h => cmean_congr P W F h
  rw [this]
  ring

theorem abs_covW_le {W F G : Row V → ℝ} (hW : ∀ σ, 0 ≤ W σ) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hF : ∀ σ, |F σ| ≤ K) (hG : ∀ σ, |G σ| ≤ M) : |covW W F G| ≤ 2 * (K * M) := by
  unfold covW
  have h1 : |meanW W fun σ => F σ * G σ| ≤ K * M := abs_meanW_le_const hW (mul_nonneg hK hM) fun σ => by
    rw [abs_mul]; exact mul_le_mul (hF σ) (hG σ) (abs_nonneg _) hK
  have h2 : |meanW W F * meanW W G| ≤ K * M := by
    rw [abs_mul]
    exact mul_le_mul (abs_meanW_le_const hW hK hF) (abs_meanW_le_const hW hM hG) (abs_nonneg _) hK
  exact (abs_sub _ _).trans (by linarith)

/-! ### Fields -/

theorem tiltW_ising (J : V → V → ℝ) (h y : V → ℝ) : tiltW y (isingWeight J h) = isingWeight J (h + y) := by
  funext σ
  unfold tiltW isingWeight
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  ring

theorem tiltW_pinW (W : Row V → ℝ) (B : Finset V) (ξ : Row V) (y : V → ℝ) :
    tiltW y (pinW B ξ W) = pinW B ξ (tiltW y W) := by
  funext σ
  change pinW B ξ W σ * _ = _
  by_cases h : AgreeOn B ξ σ
  · rw [pinW_of_agree _ h, pinW_of_agree _ h]; rfl
  · rw [pinW_of_not _ h, pinW_of_not _ h, zero_mul]

theorem tiltW_nonneg {W : Row V → ℝ} (hW : ∀ σ, 0 ≤ W σ) (y : V → ℝ) (σ : Row V) : 0 ≤ tiltW y W σ :=
  mul_nonneg (hW σ) (Real.exp_pos _).le

theorem tiltW_sum_pos {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) (y : V → ℝ) : 0 < ∑ σ, tiltW y W σ := by
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz.ne'
  exact Finset.sum_pos' (fun σ _ => tiltW_nonneg h₀ y σ)
    ⟨ρ, mem_univ ρ, mul_pos ((h₀ ρ).lt_of_ne hρ.symm) (Real.exp_pos _)⟩

theorem continuous_meanW_tilt {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (hz : 0 < ∑ σ, W σ) (F : Row V → ℝ) :
    Continuous fun y : V → ℝ => meanW (tiltW y W) F := by
  have h1 : Continuous fun y : V → ℝ => ∑ σ, tiltW y W σ * F σ := by unfold tiltW; fun_prop
  have h2 : Continuous fun y : V → ℝ => ∑ σ, tiltW y W σ := by unfold tiltW; fun_prop
  exact h1.div h2 fun y => (tiltW_sum_pos h₀ hz y).ne'

/-! ### Oscillations -/

theorem abs_oscW_le {W F : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (B : Finset V) {M : ℝ} (hM : 0 ≤ M) (hF : ∀ σ, |F σ| ≤ M) :
    |oscW B W F| ≤ 2 * M := by
  unfold oscW
  refine (abs_sub _ _).trans ?_
  linarith [abs_meanW_le_const (pinW_nonneg h₀ B fun _ => true) hM hF,
    abs_meanW_le_const (pinW_nonneg h₀ B fun _ => false) hM hF]

end

end ReadingsAux
end IsingCompleteness
