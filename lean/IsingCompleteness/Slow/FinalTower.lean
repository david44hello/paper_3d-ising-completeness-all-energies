-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalStep

/-!
# Towers over an admissible list: norms, states and the evolution in time

`MapFacts` says what a map between families does with states: it is nearly an isometry, the image is nearly a state, and it nearly commutes with the evolution over the time one. One more cut at the beginning keeps these facts (`facts_cons`); so they hold for every tower over an admissible list (`tower_facts`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-! ### Arithmetic -/

/-- The lower bound of the norm after one more cut. -/
theorem lower_arith {x E q N α β γ : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hq : 0 ≤ q) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : N - x * q ^ 2 ≤ α ^ 2) (h2 : α ≤ (1 + x) * q) (h3 : α ≤ β + x * q)
    (h4 : β ^ 2 - 10 * E * Real.exp (4 * E) * ((1 + x) * q) ^ 2 ≤ γ ^ 2) (h5 : γ ≤ Real.exp E * ((1 + x) * q)) {δ : ℝ} (hδ : 0 ≤ δ) (h6 : γ ≤ δ + Real.exp E * (x * q)) :
    N - 10 * (x + E) * Real.exp (4 * (x + E)) * q ^ 2 ≤ δ ^ 2 := by
  have hs : ∀ (a b c : ℝ), 0 ≤ b → 0 ≤ c → a ≤ b + c → 0 ≤ a → a ^ 2 - 2 * c * a ≤ b ^ 2 := fun a b c hb hc h ha => by
    rcases le_total a c with h' | h'
    · nlinarith [mul_nonneg ha (sub_nonneg.2 h'), mul_nonneg hc ha, sq_nonneg b]
    · have := pow_le_pow_left₀ (sub_nonneg.2 h') (by linarith : a - c ≤ b) 2
      nlinarith [sq_nonneg c]
  have hle : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hE1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have c1 := hs α β (x * q) hβ (by positivity) h3 hα
  have c2 := hs γ δ (Real.exp E * (x * q)) hδ (by positivity) h6 hγ
  have c3 : 2 * (x * q) * α ≤ 2 * x * (1 + x) * q ^ 2 := by
    calc _ ≤ 2 * (x * q) * ((1 + x) * q) := by gcongr
      _ = _ := by ring
  have c4 : 2 * (Real.exp E * (x * q)) * γ ≤ 2 * (Real.exp E * Real.exp E) * x * (1 + x) * q ^ 2 := by
    calc _ ≤ 2 * (Real.exp E * (x * q)) * (Real.exp E * ((1 + x) * q)) := by gcongr
      _ = _ := by ring
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (4 * (x + E)) := ⟨_, rfl⟩
  have g1 : G = Real.exp x ^ 4 * Real.exp E ^ 4 := by rw [hG, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have g2 : Real.exp (4 * E) = Real.exp E ^ 4 := by rw [← Real.exp_nat_mul]; congr 1
  have hxp2 : 1 + x ≤ Real.exp x ^ 4 := hle.trans (le_self_pow₀ hx1 (by norm_num))
  have hxp3 : (1 + x) ^ 2 ≤ Real.exp x ^ 4 := (pow_le_pow_left₀ (by linarith) hle 2).trans (pow_le_pow_right₀ hx1 (by norm_num))
  have hEp4 : 1 ≤ Real.exp E ^ 4 := one_le_pow₀ hE1
  have hEE : Real.exp E * Real.exp E ≤ Real.exp E ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ hE1 (by norm_num)
  have hxp4 : 1 ≤ Real.exp x ^ 4 := one_le_pow₀ hx1
  have k1 : 1 ≤ G := by rw [g1]; exact one_le_mul_of_one_le_of_one_le hxp4 hEp4
  have k2 : 1 + x ≤ G := by rw [g1]; exact hxp2.trans (le_mul_of_one_le_right (by positivity) hEp4)
  have k3 : (Real.exp E * Real.exp E) * (1 + x) ≤ G := by rw [g1, mul_comm]; exact mul_le_mul hxp2 hEE (by positivity) (by positivity)
  have k4 : Real.exp (4 * E) * (1 + x) ^ 2 ≤ G := by rw [g1, g2, mul_comm]; exact mul_le_mul_of_nonneg_right hxp3 (by positivity)
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hG0 : 0 ≤ G := by linarith
  have m1 : x * q ^ 2 ≤ x * G * q ^ 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx k1) hq2
  have m2 : 2 * x * (1 + x) * q ^ 2 ≤ 2 * x * G * q ^ 2 := by gcongr
  have m3 : 2 * (Real.exp E * Real.exp E) * x * (1 + x) * q ^ 2 ≤ 2 * x * G * q ^ 2 := by
    calc _ = 2 * x * ((Real.exp E * Real.exp E) * (1 + x)) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have m4 : 10 * E * Real.exp (4 * E) * ((1 + x) * q) ^ 2 ≤ 10 * E * G * q ^ 2 := by
    calc _ = 10 * E * (Real.exp (4 * E) * (1 + x) ^ 2) * q ^ 2 := by ring
      _ ≤ _ := by gcongr
  have m5 : 0 ≤ x * G * q ^ 2 := by positivity
  rw [← hG]
  nlinarith

/-- The error of the evolution after one more cut. -/
theorem evol_arith {x E q e : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hq : 0 ≤ q) (he : 0 ≤ e) :
    Real.exp E * (x * q) + Real.exp E * (((1 + x) * e + 3 * x * q) + 5 * E * ((1 + x) * q)) + Real.exp E * (x * q) ≤ Real.exp (x + E) * (e + 5 * (x + E) * q) := by
  have hle : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have k1 : (1 + x) * e + 3 * x * q + 5 * E * ((1 + x) * q) + 2 * (x * q) ≤ Real.exp x * (e + 5 * (x + E) * q) := by
    have k2 : (1 + x) * e ≤ Real.exp x * e := mul_le_mul_of_nonneg_right hle he
    have k3 : 5 * E * ((1 + x) * q) ≤ Real.exp x * (5 * E * q) := by
      calc _ = (1 + x) * (5 * E * q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)
    have k4 : 5 * x * q ≤ Real.exp x * (5 * x * q) := le_mul_of_one_le_left (by positivity) hx1
    nlinarith
  rw [Real.exp_add]
  calc _ = Real.exp E * ((1 + x) * e + 3 * x * q + 5 * E * ((1 + x) * q) + 2 * (x * q)) := by ring
    _ ≤ Real.exp E * (Real.exp x * (e + 5 * (x + E) * q)) := by gcongr
    _ = _ := by ring

/-- The distance from a state after one more cut. -/
theorem state_arith {x E q : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hq : 0 ≤ q) : Real.exp E * (x * q) + E * Real.exp E * ((1 + x) * q) ≤ (x + E) * Real.exp (x + E) * q := by
  have hle : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h7 : Real.exp E * (x * q) ≤ x * (Real.exp x * Real.exp E) * q := by
    calc _ = 1 * (Real.exp E * (x * q)) := (one_mul _).symm
      _ ≤ Real.exp x * (Real.exp E * (x * q)) := by gcongr
      _ = _ := by ring
  have h8 : E * Real.exp E * ((1 + x) * q) ≤ E * (Real.exp x * Real.exp E) * q := by
    calc _ = (1 + x) * (E * Real.exp E * q) := by ring
      _ ≤ Real.exp x * (E * Real.exp E * q) := by gcongr
      _ = _ := by ring
  rw [Real.exp_add]; linarith

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- The first scale of the list, or `M`. -/
def topS (M : ℝ) (ρs : List ℝ) : ℝ := ρs.headD M

/-- What a map between families does with states. `E` bounds the errors, `Λ` the growth of the energies; the states at the beginning belong to the scale `top`, the ones at the end to the scale `M`. -/
structure MapFacts (Em : T.Embedding ω) (P : CalcParam) (M E Λ top : ℝ) {I J : Idx} (B : Reg I) (B' : Reg J) (A : T.Fam I →L[ℂ] T.Fam J) : Prop where
  norm : ‖A‖ ≤ Real.exp E
  state : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp Λ * Y' ≤ P.Y → IsState Em 1 top Y' q B v → ∃ u, IsState Em 1 M (Real.exp Λ * Y') (Real.exp E * q) B' u ∧ ‖A v - u‖ ≤ E * Real.exp E * q
  lower : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp Λ * Y' ≤ P.Y → IsState Em 1 top Y' q B v → ‖v‖ ^ 2 - 10 * E * Real.exp (4 * E) * q ^ 2 ≤ ‖A v‖ ^ 2
  evol : ∀ (v v' : T.Fam I) (Y' q e : ℝ), 0 ≤ Y' → Real.exp Λ * Y' ≤ P.Y → IsState Em 1 top Y' q B v → IsState Em 1 top Y' q B v' → ‖v' - T.evolF I 1 v‖ ≤ e →
    ‖A v' - T.evolF J 1 (A v)‖ ≤ Real.exp E * (e + 5 * E * q)

theorem facts_nil (M : ℝ) {I : Idx} (B : Reg I) : MapFacts Em P M 0 0 M B B (ContinuousLinearMap.id ℂ (T.Fam I)) where
  norm := by rw [Real.exp_zero]; exact ContinuousLinearMap.norm_id_le
  state v Y' q _ _ hv := ⟨v, by rw [Real.exp_zero, one_mul, one_mul]; exact hv, by
    change ‖v - v‖ ≤ _
    rw [sub_self, norm_zero, zero_mul, zero_mul]⟩
  lower v Y' q _ _ hv := by
    change ‖v‖ ^ 2 - 10 * 0 * Real.exp (4 * 0) * q ^ 2 ≤ ‖v‖ ^ 2
    rw [mul_zero, zero_mul, zero_mul, sub_zero]
  evol v v' Y' q e _ _ _ _ he := by
    change ‖v' - T.evolF I 1 v‖ ≤ _
    rw [Real.exp_zero, one_mul, mul_zero, zero_mul, add_zero]; exact he

/-- **One more cut at the beginning.** `A` stands for the cut at the scale `ρ`. -/
theorem facts_cons {M x r ρ E Λ top C₃ : ℝ} {I J : Idx} {B : Reg I} {B' : Reg J} {A : T.Fam I →L[ℂ] T.Fam I.split} (hx0 : 0 ≤ x) (hρ : 3 ≤ ρ) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ)
    (hnorm : ‖A‖ ≤ 1 + x)
    (hstate : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v →
      (∃ u, IsState Em r ρ (Real.exp (1 / Real.log ρ) * Y') ((1 + x) * q) (splitReg C₃ ρ I) u ∧ ‖A v - u‖ ≤ x * q) ∧ ‖v‖ ^ 2 - x * q ^ 2 ≤ ‖A v‖ ^ 2)
    (hevol : ∀ (v v' : T.Fam I) (Y' q e : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v → IsState Em 1 ρ Y' q B v' → ‖v' - T.evolF I 1 v‖ ≤ e → ‖A v' - T.evolF I.split 1 (A v)‖ ≤ (1 + x) * e + x * q)
    (htop : top ^ (1 / 20 : ℝ) ≤ r * ρ ^ (1 / 20 : ℝ)) {R : T.Fam I.split →L[ℂ] T.Fam J} (ih : MapFacts Em P M E Λ top (splitReg C₃ ρ I) B' R) :
    MapFacts Em P M (x + E) (1 / Real.log ρ + Λ) ρ B B' (R.comp A) := by
  have hle : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hEp := Real.exp_pos E
  have hΛadd : Real.exp (1 / Real.log ρ + Λ) = Real.exp Λ * Real.exp (1 / Real.log ρ) := by rw [Real.exp_add, mul_comm]
  have hΛ1 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  -- the state after the first cut
  have step : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ + Λ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v → 0 ≤ Real.exp (1 / Real.log ρ) * Y' ∧ Real.exp Λ * (Real.exp (1 / Real.log ρ) * Y') ≤ P.Y ∧
      ∃ u, IsState Em 1 top (Real.exp (1 / Real.log ρ) * Y') ((1 + x) * q) (splitReg C₃ ρ I) u ∧ ‖A v - u‖ ≤ x * q ∧ ‖v‖ ^ 2 - x * q ^ 2 ≤ ‖A v‖ ^ 2 := by
    intro v Y' q hY' hY hv
    have h1 : 0 ≤ Real.exp (1 / Real.log ρ) * Y' := mul_nonneg (Real.exp_pos _).le hY'
    have h2 : Real.exp Λ * (Real.exp (1 / Real.log ρ) * Y') ≤ P.Y := by rw [← mul_assoc, ← hΛadd]; exact hY
    obtain ⟨⟨u, hu, hu'⟩, hn⟩ := hstate v Y' q hY' ((le_mul_of_one_le_left h1 hΛ1).trans h2) hv
    exact ⟨h1, h2, u, IsState.relax hu le_rfl le_rfl (by rw [one_mul]; exact htop), hu', hn⟩
  have hmap : ∀ (p p' : T.Fam I.split) (b : ℝ), ‖p - p'‖ ≤ b → ‖R p - R p'‖ ≤ Real.exp E * b := fun p p' b hb => by
    rw [← map_sub]; exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ih.norm hb (norm_nonneg _) hEp.le)
  refine ⟨?_, fun v Y' q hY' hY hv => ?_, fun v Y' q hY' hY hv => ?_, fun v v' Y' q e hY' hY hv hv' he => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Real.exp_add, mul_comm (Real.exp x)]
    exact mul_le_mul ih.norm (hnorm.trans hle) (norm_nonneg _) hEp.le
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    obtain ⟨h1, h2, u, hu, hu', -⟩ := step v Y' q hY' hY hv
    obtain ⟨u₂, h3, h4⟩ := ih.state u _ _ h1 h2 hu
    refine ⟨u₂, IsState.relax h3 (by rw [← mul_assoc, ← hΛadd]) ?_ le_rfl, ?_⟩
    · rw [Real.exp_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hq
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle hEp.le
    · change ‖R (A v) - u₂‖ ≤ _
      exact ((norm_sub_le_norm_sub_add_norm_sub _ (R u) _).trans (add_le_add (hmap _ _ _ hu') h4)).trans (state_arith hx0 hE hq)
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    obtain ⟨h1, h2, u, hu, hu', hn⟩ := step v Y' q hY' hY hv
    have h5 := ih.lower u _ _ h1 h2 hu
    have hAv : ‖A v‖ ≤ (1 + x) * q := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hnorm hv.norm (norm_nonneg _) (by linarith))
    have hRu : ‖R u‖ ≤ Real.exp E * ((1 + x) * q) := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ih.norm hu.norm (norm_nonneg _) hEp.le)
    have c1 : ‖A v‖ ≤ ‖u‖ + x * q := by linarith [norm_sub_norm_le (A v) u]
    have c2 : ‖R u‖ ≤ ‖R (A v)‖ + Real.exp E * (x * q) := by
      have := norm_sub_norm_le (R u) (R (A v)); rw [norm_sub_rev] at this; linarith [hmap _ _ _ hu']
    exact lower_arith hx0 hE hq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hn hAv c1 h5 hRu (norm_nonneg _) c2
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    obtain ⟨h1, h2, u, hu, hu1, -⟩ := step v Y' q hY' hY hv
    obtain ⟨-, -, u', hu', hu1', -⟩ := step v' Y' q hY' hY hv'
    have he0 : 0 ≤ e := (norm_nonneg _).trans he
    have hYρ : Real.exp (1 / Real.log ρ) * Y' ≤ P.Y := (le_mul_of_one_le_left h1 hΛ1).trans h2
    have c1 := hevol v v' Y' q e hY' hYρ hv hv' he
    have c2 : ‖u' - T.evolF I.split 1 u‖ ≤ (1 + x) * e + 3 * x * q := by
      have : u' - T.evolF I.split 1 u = -(A v' - u') + (A v' - T.evolF I.split 1 (A v)) + T.evolF I.split 1 (A v - u) := by rw [map_sub]; abel
      rw [this]
      refine norm_add₃_le.trans ?_
      rw [norm_neg, evolF_norm]
      linarith
    have c3 := ih.evol u u' _ _ _ h1 h2 hu hu' c2
    change ‖R (A v') - T.evolF J 1 (R (A v))‖ ≤ _
    have c6 : R (A v') - T.evolF J 1 (R (A v)) = (R (A v') - R u') + (R u' - T.evolF J 1 (R u)) + -(T.evolF J 1 (R (A v) - R u)) := by rw [map_sub]; abel
    rw [c6]
    refine norm_add₃_le.trans ?_
    rw [norm_neg, evolF_norm]
    exact (add_le_add (add_le_add (hmap _ _ _ hu1') c3) (hmap _ _ _ hu1)).trans (evol_arith hx0 hE hq he0)

/-- The radius of the balls after the cuts of the list. -/
def endX (C₃ : ℝ) : List ℝ → ℝ → ℝ
  | [], X => X
  | ρ :: rest, _ => endX C₃ rest (C₃ * ρ)

theorem tower_inBalls (𝒞 : Calculus Em P) (Z : Cut) (C₃ : ℝ) : ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → InBalls (endX C₃ ρs X) (𝒞.tower Z C₃ ρs I B).reg
  | [], _, _, _, h => h
  | ρ :: rest, I, _, _, _ => tower_inBalls 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I)

/-- **Towers over admissible lists.** -/
theorem tower_facts (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
    MapFacts Em P M (D * errS (P.δ / 4) ρs) (logS ρs) (topS M ρs) B (𝒞.tower Z C₃ ρs I B).reg (𝒞.tower Z C₃ ρs I B).map := by
  obtain ⟨D, r, L₁, hD, hr, hL₁, hcut⟩ := exists_cutFacts 𝒞 h hC₃
  obtain ⟨L₂, hL₂, hroom⟩ := exists_room r⁻¹
  obtain ⟨L₃, hL₃, hlog⟩ := logS_le
  refine ⟨D, max L₁ (max L₂ L₃), hD, hL₁.trans (le_max_left _ _), fun M hM ρs => ?_⟩
  have hM1 : L₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : L₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : L₃ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 1 ≤ M := by linarith
  have hMsq : M ≤ M ^ 2 := le_self_pow₀ hM0 (by norm_num)
  induction ρs with
  | nil =>
    intro I B X hB hadm
    have e1 : D * errS (P.δ / 4) [] = 0 := by simp [errS]
    have e2 : logS [] = 0 := by simp [logS]
    rw [e1, e2]
    exact facts_nil M B
  | cons ρ rest ih =>
    intro I B X hB hadm
    obtain ⟨h1, h2, h3, h4⟩ := hadm
    have hρM : M ≤ ρ := hMsq.trans h1
    have hρ0 : 0 < ρ := by linarith
    have htop : topS M rest ^ 2 ≤ ρ := by
      rcases rest with _ | ⟨σ, r'⟩
      · exact h1
      · exact h2 σ List.mem_cons_self
    have htop0 : 0 ≤ topS M rest := by
      rcases rest with _ | ⟨σ, r'⟩
      · change 0 ≤ M; linarith
      · change 0 ≤ σ; nlinarith [h4.1]
    have htop' : topS M rest ^ (1 / 20 : ℝ) ≤ r * ρ ^ (1 / 20 : ℝ) := by
      have e1 : topS M rest ^ (1 / 20 : ℝ) = (topS M rest ^ 2) ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul htop0]; norm_num
      have e2 : ρ ^ (1 / 20 : ℝ) = ρ ^ (1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hρ0]; norm_num
      have e3 := (hroom ρ (hM2.trans hρM)).2.2
      have e4 : 0 ≤ ρ ^ (1 / 40 : ℝ) := Real.rpow_nonneg hρ0.le _
      have e5 : 1 ≤ r * ρ ^ (1 / 40 : ℝ) := by rwa [inv_le_iff_one_le_mul₀' hr] at e3
      rw [e1, e2]
      calc _ ≤ ρ ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) htop (by norm_num)
        _ ≤ r * ρ ^ (1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := le_mul_of_one_le_left e4 e5
        _ = _ := by ring
    have hc := hcut ρ (hM1.trans hρM) I B X hB h3
    have key := facts_cons (mul_nonneg hD (Real.rpow_nonneg hρ0.le (-(P.δ / 4)))) (by linarith) (mul_nonneg hD (errS_nonneg hM0 h4)) (hlog hM3 h4).1 hc.norm hc.state hc.evol htop' (ih I.split (splitReg C₃ ρ I) (C₃ * ρ) (inBalls_split C₃ ρ I) h4)
    have e1 : D * errS (P.δ / 4) (ρ :: rest) = D * ρ ^ (-(P.δ / 4)) + D * errS (P.δ / 4) rest := by simp only [errS, List.map_cons, List.sum_cons]; ring
    have e2 : logS (ρ :: rest) = 1 / Real.log ρ + logS rest := by simp only [logS, List.map_cons, List.sum_cons]
    rw [e1, e2]
    exact key

end

end IsingCompleteness.Fin6
