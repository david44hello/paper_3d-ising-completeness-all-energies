-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Proofs.Readings.Order
public import IsingCompleteness.Proofs.Readings.Observe

/-!
# Screening: the spins on the patches of a separating set are revealed one after the other
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Continuity in the data -/

theorem continuous_mean_tilt {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (F : Row V → ℝ) :
    Continuous fun y : V → ℝ => meanW (tiltW y W) F := by
  by_cases hz : 0 < ∑ σ, W σ
  · exact continuous_meanW_tilt h₀ hz F
  · have h1 : ∑ σ, W σ = 0 := le_antisymm (not_lt.1 hz) (Finset.sum_nonneg fun σ _ => h₀ σ)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => h₀ σ).1 h1
    have : (fun y : V → ℝ => meanW (tiltW y W) F) = fun _ => 0 := by
      funext y
      unfold meanW tiltW
      rw [Finset.sum_eq_zero fun σ hσ => by rw [h2 σ hσ, zero_mul, zero_mul], zero_div]
    rw [this]
    exact continuous_const

theorem continuous_mean_pin {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (P : Finset V) (ξ : Row V) (F : Row V → ℝ) :
    Continuous fun y : V → ℝ => meanW (pinW P ξ (tiltW y W)) F := by
  simp only [← tiltW_pinW]
  exact continuous_mean_tilt (pinW_nonneg h₀ P ξ) F

theorem continuous_cov_pin {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (P : Finset V) (ξ : Row V) (F G : Row V → ℝ) :
    Continuous fun y : V → ℝ => covW (pinW P ξ (tiltW y W)) F G := by
  unfold covW
  exact (continuous_mean_pin h₀ P ξ _).sub ((continuous_mean_pin h₀ P ξ _).mul (continuous_mean_pin h₀ P ξ _))

theorem continuous_osc_pin {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (B P : Finset V) (ξ : Row V) (F : Row V → ℝ) :
    Continuous fun y : V → ℝ => oscW B (pinW P ξ (tiltW y W)) F := by
  simp only [← tiltW_pinW]
  unfold oscW
  exact (continuous_mean_pin (pinW_nonneg h₀ P ξ) B _ F).sub (continuous_mean_pin (pinW_nonneg h₀ P ξ) B _ F)

theorem continuous_mean_family {W : Row V → ℝ} (h₀ : ∀ σ, 0 ≤ W σ) (H : (V → ℝ) → Row V → ℝ)
    (hH : ∀ σ, Continuous fun y => H y σ) : Continuous fun y : V → ℝ => meanW (tiltW y W) (H y) := by
  have : (fun y : V → ℝ => meanW (tiltW y W) (H y)) = fun y => ∑ σ, H y σ * meanW (tiltW y W) (fun ρ => if ρ = σ then 1 else 0) := by
    funext y
    simp only [← meanW_const_mul, ← meanW_sum]
    congr 1
    funext ρ
    simp
  rw [this]
  exact continuous_finset_sum _ fun σ _ => (hH σ).mul (continuous_mean_tilt h₀ _)

/-! ### One patch -/

variable (J : V → V → ℝ) (hsymm : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)

theorem ising_pos (h : V → ℝ) (σ : Row V) : 0 < isingWeight J h σ := Real.exp_pos _

theorem pin2_pos {W : Row V → ℝ} (hW : ∀ σ, 0 < W σ) {B P : Finset V} (hBP : Disjoint B P) (ξ σ : Row V) :
    0 < ∑ ρ, pinW B ξ (pinW P σ W) ρ := by
  have h0 := pinW_nonneg (pinW_nonneg (fun σ => (hW σ).le) P σ) B ξ
  refine Finset.sum_pos' (fun ρ _ => h0 ρ) ⟨fun x => if x ∈ B then ξ x else σ x, Finset.mem_univ _, ?_⟩
  rw [pinW_of_agree _ fun x hx => (ite_eq_left hx).symm,
    pinW_of_agree _ fun x hx => (ite_eq_right (Finset.disjoint_right.1 hBP hx)).symm]
  exact hW _

include hJ in
theorem cmean_between (h : V → ℝ) {B P : Finset V} (hBP : Disjoint B P) (σ ξ : Row V) {F : Row V → ℝ} (hF : Monotone F) :
    meanW (pinW B (fun _ => false) (pinW P σ (isingWeight J h))) F ≤ meanW (pinW B ξ (pinW P σ (isingWeight J h))) F ∧
      meanW (pinW B ξ (pinW P σ (isingWeight J h))) F ≤ meanW (pinW B (fun _ => true) (pinW P σ (isingWeight J h))) F := by
  have hW := ising_pos J h
  have h0 : ∀ ρ, 0 ≤ isingWeight J h ρ := fun ρ => (hW ρ).le
  have h1 := pinW_nonneg h0 P σ
  have hD := (dom_ising J hJ h).pin h0 h0 P (ξ₁ := σ) (ξ₂ := σ) fun _ _ => le_rfl
  exact ⟨dom_mean (pinW_nonneg h1 B _) (pinW_nonneg h1 B _) (hD.pin h1 h1 B fun x _ => Bool.false_le _)
      (pin2_pos hW hBP _ _) (pin2_pos hW hBP _ _) hF,
    dom_mean (pinW_nonneg h1 B _) (pinW_nonneg h1 B _) (hD.pin h1 h1 B fun x _ => Bool.le_true _)
      (pin2_pos hW hBP _ _) (pin2_pos hW hBP _ _) hF⟩

include hJ in
/-- If the spins on `B` are revealed, the covariance changes at most by the oscillation. -/
theorem cov_step (h : V → ℝ) (B P : Finset V) (σ : Row V) (F G : Row V → ℝ) (hF : Monotone F) (M : ℝ)
    (hG : ∀ σ, |G σ| ≤ M) :
    |covW (pinW P σ (isingWeight J h)) F G| ≤
      meanW (pinW P σ (isingWeight J h)) (fun σ' => |covW (pinW (B ∪ P) σ' (isingWeight J h)) F G|) +
        M * oscW (B \ P) (pinW P σ (isingWeight J h)) F := by
  have hW := ising_pos J h
  set W := isingWeight J h with hWd
  set U := pinW P σ W with hU
  have hU0 : ∀ ρ, 0 ≤ U ρ := pinW_nonneg (fun ρ => (hW ρ).le) P σ
  have hUz : 0 < ∑ ρ, U ρ := pinW_sum_pos hW P σ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG σ)
  have hdis : Disjoint (B \ P) P := Finset.sdiff_disjoint
  rw [covW_reveal U F G hU0 (B \ P)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_meanW_le hU0).trans_eq (meanW_congr fun σ' hσ' => ?_)
    rw [hU, pinW_congr W (agree_of_pinW_ne hσ'), pinW_union, Finset.sdiff_union_self_eq_union]
  · set c := cmean (B \ P) U F with hc
    have hb : ∀ σ', |c σ' - meanW U c| ≤ oscW (B \ P) U F := by
      have hlo : meanW (pinW (B \ P) (fun _ => false) U) F ≤ meanW U c :=
        (meanW_const hUz _).symm.trans_le (meanW_mono hU0 fun σ' => (cmean_between J hJ h hdis σ σ' hF).1)
      have hhi : meanW U c ≤ meanW (pinW (B \ P) (fun _ => true) U) F :=
        (meanW_mono hU0 fun σ' => (cmean_between J hJ h hdis σ σ' hF).2).trans_eq (meanW_const hUz _)
      intro σ'
      have h1 : meanW (pinW (B \ P) (fun _ => false) U) F ≤ c σ' := (cmean_between J hJ h hdis σ σ' hF).1
      have h2 : c σ' ≤ meanW (pinW (B \ P) (fun _ => true) U) F := (cmean_between J hJ h hdis σ σ' hF).2
      unfold oscW
      rw [abs_le]
      constructor <;> linarith
    have e : meanW U (fun σ' => c σ' * G σ') - meanW U c * meanW U G =
        meanW U fun σ' => (c σ' - meanW U c) * G σ' := by
      rw [← meanW_const_mul, ← meanW_sub]
      congr 1
      funext σ'
      ring
    rw [e]
    have hosc : 0 ≤ oscW (B \ P) U F := (abs_nonneg _).trans (hb σ)
    refine abs_meanW_le_const hU0 (mul_nonneg hM hosc) fun σ' => ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hG σ') (hb σ') (abs_nonneg _) hM

include hJ in
theorem chain_step (h : V → ℝ) (B P : Finset V) (F G : Row V → ℝ) (hF : Monotone F) (M : ℝ) (hG : ∀ σ, |G σ| ≤ M) :
    meanW (isingWeight J h) (fun σ => |covW (pinW P σ (isingWeight J h)) F G|) ≤
      meanW (isingWeight J h) (fun σ => |covW (pinW (B ∪ P) σ (isingWeight J h)) F G|) +
        M * meanW (isingWeight J h) (fun σ => oscW (B \ P) (pinW P σ (isingWeight J h)) F) := by
  have h0 : ∀ σ, 0 ≤ isingWeight J h σ := fun σ => (ising_pos J h σ).le
  refine (meanW_mono h0 fun σ => cov_step J hJ h B P σ F G hF M hG).trans_eq ?_
  rw [meanW_add, meanW_const_mul, tower _ _ h0 P]

include hsymm hJ in
/-- The pins in the large cube `D` are removed, and the patch is enlarged to `B`. -/
theorem osc_step (h : V → ℝ) (B D P : Finset V) (hBD : B ⊆ D) (F : Row V → ℝ) (hF : Monotone F) :
    meanW (isingWeight J h) (fun σ => oscW (B \ P) (pinW P σ (isingWeight J h)) F) ≤
      meanW (isingWeight J h) (fun σ => oscW B (pinW (P \ D) σ (isingWeight J h)) F) := by
  have h0 : ∀ σ, 0 ≤ isingWeight J h σ := fun σ => (ising_pos J h σ).le
  rw [← tower _ _ h0 (P \ D)]
  refine meanW_mono h0 fun η => ?_
  have hBP : Disjoint B (P \ D) := Finset.disjoint_of_subset_left hBD Finset.disjoint_sdiff
  have h1 : Disjoint (B \ P) (P \ D) := Finset.disjoint_of_subset_left Finset.sdiff_subset hBP
  have h2 : Disjoint (B \ P) (P ∩ D) := Finset.disjoint_of_subset_right Finset.inter_subset_left Finset.sdiff_disjoint
  have h3 : Disjoint (P ∩ D) (P \ D) := (Finset.disjoint_sdiff_inter P D).symm
  refine Eq.trans_le ?_ ((osc_reveal_pins J hsymm hJ h (P \ D) η (B \ P) (P ∩ D) h1 h2 h3 F hF).trans
    (osc_mono J hsymm hJ h (P \ D) η (B \ P) B Finset.sdiff_subset hBP F hF))
  refine meanW_congr fun σ hσ => ?_
  rw [pinW_congr (isingWeight J h) (agree_of_pinW_ne hσ), pinW_union, Finset.union_comm, Finset.sdiff_union_inter]

include hsymm hJ in
/-- **Screening.** If the patches `B i` separate `F` from `G`, and the oscillation of `F` at each patch is small after the observations for all pins outside
of the cube `D i`, then the conditional covariance given the observations is small in the mean. -/
theorem screen (h : V → ℝ) (τ : V → ℝ) (F G : Row V → ℝ) (hF : Monotone F) (K M : ℝ) (hFK : ∀ σ, |F σ| ≤ K)
    (hG : ∀ σ, |G σ| ≤ M) {m : ℕ} (B D : Fin m → Finset V) (hBD : ∀ i, B i ⊆ D i) (κ : ℝ)
    (hosc : ∀ i, ∀ P : Finset V, Disjoint (D i) P → ∀ η : Row V, obsMean τ (pinW P η (isingWeight J h))
      (fun y => oscW (B i) (tiltW y (pinW P η (isingWeight J h))) F) ≤ κ)
    (hsep : ∀ (y : V → ℝ) (η : Row V), covW (pinW (Finset.univ.biUnion B) η (tiltW y (isingWeight J h))) F G = 0) :
    obsMean τ (isingWeight J h) (fun y => |covW (tiltW y (isingWeight J h)) F G|) ≤ m * (M * κ) := by
  classical
  have hW := ising_pos J h
  set W := isingWeight J h with hWd
  have h0 : ∀ σ, 0 ≤ W σ := fun σ => (hW σ).le
  have hz : 0 < ∑ σ, W σ := by simpa only [pinW_empty] using pinW_sum_pos hW ∅ fun _ => true
  have hK : 0 ≤ K := (abs_nonneg _).trans (hFK fun _ => true)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hG fun _ => true)
  let a : Finset V → (V → ℝ) → ℝ := fun P y => meanW (tiltW y W) fun σ => |covW (pinW P σ (tiltW y W)) F G|
  let b : Finset V → Finset V → (V → ℝ) → ℝ := fun B P y => meanW (tiltW y W) fun σ => oscW B (pinW P σ (tiltW y W)) F
  have ha : ∀ P, Continuous (a P) := fun P => continuous_mean_family h0 _ fun σ => (continuous_cov_pin h0 P σ F G).abs
  have hb : ∀ B P, Continuous (b B P) := fun B P => continuous_mean_family h0 _ fun σ => continuous_osc_pin h0 B P σ F
  have ha' : ∀ P y, |a P y| ≤ 2 * (K * M) := fun P y =>
    abs_meanW_le_const (tiltW_nonneg h0 y) (by positivity) fun σ => by
      rw [abs_abs]; exact abs_covW_le (pinW_nonneg (tiltW_nonneg h0 y) P σ) hK hM hFK hG
  have hb' : ∀ B P y, |b B P y| ≤ 2 * K := fun B P y =>
    abs_meanW_le_const (tiltW_nonneg h0 y) (by positivity) fun σ => by
      exact abs_oscW_le (pinW_nonneg (tiltW_nonneg h0 y) P σ) B hK hFK
  have hosc' : ∀ i P, obsMean τ W (b (B i \ P) P) ≤ κ := by
    intro i P
    have h1 : obsMean τ W (b (B i \ P) P) ≤ obsMean τ W (b (B i) (P \ D i)) := by
      refine obsMean_mono h0 τ (hb _ _).measurable (hb _ _).measurable (2 * K) (hb' _ _) (hb' _ _) fun y => ?_
      have := osc_step J hsymm hJ (h + y) (B i) (D i) P (hBD i) F hF
      rw [← tiltW_ising] at this
      exact this
    refine h1.trans ?_
    have h2 := obs_exchange hW τ (P \ D i) (fun y σ => oscW (B i) (pinW (P \ D i) σ (tiltW y W)) F)
      (fun y σ σ' hσ => by rw [pinW_congr _ hσ]) (fun σ => (continuous_osc_pin h0 _ _ σ F).measurable) (2 * K)
      (fun y σ => abs_oscW_le (pinW_nonneg (tiltW_nonneg h0 y) _ σ) _ hK hFK)
    refine h2.trans_le ((meanW_mono h0 fun η => ?_).trans_eq (meanW_const hz κ))
    simp only [← tiltW_pinW]
    exact hosc i _ Finset.disjoint_sdiff η
  have hstep : ∀ i P, obsMean τ W (a P) ≤ obsMean τ W (a (B i ∪ P)) + M * κ := by
    intro i P
    have h1 : obsMean τ W (a P) ≤ obsMean τ W (fun y => a (B i ∪ P) y + M * b (B i \ P) P y) := by
      refine obsMean_mono h0 τ (ha P).measurable ((ha _).measurable.add ((hb _ _).measurable.const_mul M))
        (2 * (K * M) + M * (2 * K)) (fun y => (ha' P y).trans (by nlinarith [mul_nonneg hK hM])) (fun y => ?_) fun y => ?_
      · refine (abs_add_le _ _).trans (add_le_add (ha' _ y) ?_)
        rw [abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_left (hb' _ _ y) hM
      · have := chain_step J hJ (h + y) (B i) P F G hF M hG
        rw [← tiltW_ising] at this
        exact this
    refine h1.trans ?_
    rw [obsMean_add τ (ha _).measurable ((hb _ _).measurable.const_mul M) (2 * (K * M) + M * (2 * K))
      (fun y => (ha' _ y).trans (by nlinarith [mul_nonneg hK hM])) fun y => ?_, obsMean_const_mul]
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hosc' i P) hM)
    · rw [abs_mul, abs_of_nonneg hM]
      nlinarith [mul_le_mul_of_nonneg_left (hb' (B i \ P) P y) hM, mul_nonneg hK hM]
  have hall : ∀ s : Finset (Fin m), obsMean τ W (a ∅) ≤ obsMean τ W (a (s.biUnion B)) + s.card * (M * κ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hi]
      push_cast
      linarith [hstep i (s.biUnion B)]
  have e0 : (fun y => |covW (tiltW y W) F G|) = a ∅ := by
    funext y
    simp only [a, pinW_empty]
    exact (meanW_const (tiltW_sum_pos h0 hz y) _).symm
  rw [e0]
  refine (hall Finset.univ).trans ?_
  have e1 : a (Finset.univ.biUnion B) = fun _ => 0 * 0 := by
    funext y
    simp only [a, hsep, abs_zero, mul_zero]
    exact meanW_const (tiltW_sum_pos h0 hz y) 0
  rw [e1, obsMean_const_mul, zero_mul, zero_add, Finset.card_univ, Fintype.card_fin]

end

end ReadingsAux
end IsingCompleteness
