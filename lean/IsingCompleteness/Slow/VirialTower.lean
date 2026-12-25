-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialCalc
public import IsingCompleteness.Slow.VirialScales

/-!
# Towers of splitting maps (Lemma 6.9 of the paper)

`TS L M X B v`: `v` is a state for the tower with the threshold `M` that begins with regions in balls of radius `X`. The image of the tower is a state at the scale `M`, the tower almost commutes with the evolution in time, and the value of a
function changes little if the threshold is halved.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

/-- Every factor has a ball of radius `X`. -/
def Ball {I : Idx} (X : ℝ) (B : Reg I) : Prop := ∀ w, ∃ z : I.ι w → Plane, B w ⊆ {x | dist x.2 (z x.1) ≤ X}

theorem Ball.nbhd {I : Idx} {X s : ℝ} {B : Reg I} (h : Ball X B) : Ball (X + s) (Reg.nbhd s B) := fun w => by
  obtain ⟨z, hz⟩ := h w
  refine ⟨z, ?_⟩
  rintro x ⟨y, hy, hxy⟩
  have h1 : dist y (z x.1) ≤ X := hz hy
  have := dist_triangle x.2 y (z x.1)
  change dist x.2 (z x.1) ≤ X + s
  linarith

theorem Ball.isCell {I : Idx} {X L : ℝ} {B : Reg I} (h : Ball X B) (hX : X ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))) : IsCell L B := fun w => by
  obtain ⟨z, hz⟩ := h w
  exact ⟨z, hz.trans fun x hx => le_trans hx hX⟩

theorem ball_splitReg (C₃ L : ℝ) (I : Idx) : Ball (C₃ * L) (splitReg C₃ L I) := fun x => ⟨fun f => (L * (x.2.2 f).1, L * (x.2.2 f).2), fun _ hy => hy⟩

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- A state for the tower with the threshold `M`. -/
def TS (Em : T.Embedding ω) (P : CalcParam) (L M X : ℝ) {I : Idx} (B : Reg I) (v : T.Fam I) : Prop :=
  (nextScale L X ≤ M → IsState Em 1 M (P.Y / 2) 4 B v) ∧
    (M < nextScale L X → IsState Em 1 (nextScale L X ^ 3) (P.Y / 2 / Gf (nextScale L X)) (4 / Gf (nextScale L X)) B v)

/-- The properties of one splitting map at the scale `ρ`. -/
structure CutConst (𝒞 : Calculus Em P) (Z : Cut) (C₃ D r L₀ : ℝ) : Prop where
  norm : ∀ ρ ≥ L₀, ρ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) → ∀ (I : Idx) (B : Reg I), IsCell ρ B → ‖𝒞.op ρ B (Z.splitSym ρ I)‖ ≤ 1 + D * ρ ^ (-(P.δ / 4))
  state : ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell ρ B → (1 + 1 / Real.log ρ) * Y' ≤ P.Y → q ≤ 4 → IsState Em 1 ρ Y' q B v →
    ∃ u, IsState Em r ρ ((1 + 1 / Real.log ρ) * Y') ((1 + D * ρ ^ (-(1 / 2) : ℝ)) * q) (splitReg C₃ ρ I) u ∧ ‖𝒞.op ρ B (Z.splitSym ρ I) v - u‖ ≤ D / 4 / ρ
  evol : ∀ ρ ≥ L₀, ρ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) → ∀ (I : Idx) (B : Reg I) (v v' : T.Fam I) (Y' q e : ℝ), IsCell ρ B → IsCell ρ (Reg.nbhd (ρ ^ (1 / 4 : ℝ)) B) → Y' ≤ P.Y → (1 + 1 / Real.log ρ) * Y' ≤ P.Y → q ≤ 4 →
    IsState Em 1 ρ Y' q B v → IsState Em 1 ρ Y' q B v' → ‖v' - T.evolF I 1 v‖ ≤ e →
      ‖𝒞.op ρ B (Z.splitSym ρ I) v' - T.evolF I.split 1 (𝒞.op ρ B (Z.splitSym ρ I) v)‖ ≤ (1 + D * ρ ^ (-(P.δ / 4))) * e + D / 2 / ρ

theorem exists_cutConst (h : CutFits Z P c C) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) : ∃ r > 0, ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ CutConst 𝒞 Z C₃ D r L₀ := by
  obtain ⟨K, hK⟩ := splitSym_isSym h
  obtain ⟨r', hr', hst'⟩ := split_state 𝒞 h C₃ hC₃ 1 one_pos
  obtain ⟨C₁, L₁, h1⟩ := hst' 1
  obtain ⟨C₂, L₂, h2⟩ := split_evol 𝒞 h 1 one_pos
  obtain ⟨C₄, L₄, h4⟩ := 𝒞.norm_le K
  obtain ⟨C₅, L₅, h5⟩ := 𝒞.region K 1 one_pos 1
  obtain ⟨L₆, h6⟩ := splitSym_tame h 𝒞.r₀ 𝒞.r₀_pos.le
  let D : ℝ := 16 * |C₁| + 8 * |C₂| + |C₄| + 8 * |C₅|
  have hD : 0 ≤ D := by positivity
  have d1 : C₁ ≤ D := by simp only [D]; linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg C₄, abs_nonneg C₅]
  have d4 : C₄ ≤ D := by simp only [D]; linarith [le_abs_self C₄, abs_nonneg C₂, abs_nonneg C₁, abs_nonneg C₅]
  have d25 : 4 * |C₅| + 4 * |C₂| ≤ D / 2 := by simp only [D]; linarith [abs_nonneg C₁, abs_nonneg C₄]
  have d1' : 4 * |C₁| ≤ D / 4 := by simp only [D]; linarith [abs_nonneg C₂, abs_nonneg C₄, abs_nonneg C₅]
  have hnorm : ∀ ρ ≥ max 1 (max (max L₁ L₂) (max (max L₄ L₅) L₆)), ρ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) → ∀ (I : Idx) (B : Reg I), IsCell ρ B → ‖𝒞.op ρ B (Z.splitSym ρ I)‖ ≤ 1 + D * ρ ^ (-(P.δ / 4)) := fun ρ hρ hρe I B hB => by
    have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
    have hρ6 : L₆ ≤ ρ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hρ
    have hρ4 : L₄ ≤ ρ := (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hρ
    have hsym := hK ρ ρ I hρ1 le_rfl
    refine (h4 ρ hρ4 I I.split (Z.splitSym ρ I) 1 1 B hsym.1 hB (h6 ρ hρ6 ρ I B le_rfl hρe hB).1 hsym.2.2.1).trans ?_
    rw [mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right d4 (Real.rpow_nonneg (by linarith) _))
  refine ⟨r', hr', D, max 1 (max (max L₁ L₂) (max (max L₄ L₅) L₆)), hD, le_max_left _ _, hnorm, fun ρ hρ I B v Y' q hB hY hq hv => ?_, fun ρ hρ hρe I B v v' Y' q e hB hB' hY hY' hq hv hv' he => ?_⟩
  · have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
    have hρL : L₁ ≤ ρ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hρ
    have hq0 : 0 ≤ q := (norm_nonneg _).trans hv.norm
    obtain ⟨u, hu, hu'⟩ := (h1 ρ hρL I B v Y' q hB hY hv).1
    refine ⟨u, state_weaken hu le_rfl le_rfl (mul_le_mul_of_nonneg_right ?_ hq0), hu'.trans ?_⟩
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right d1 (Real.rpow_nonneg (by linarith) _))
    · have hpow : ρ ^ (-((1 : ℕ) : ℝ)) = 1 / ρ := by rw [Nat.cast_one, Real.rpow_neg_one, one_div]
      rw [hpow, div_eq_mul_one_div (D / 4)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ d1') (by positivity)
      rw [mul_comm 4]
      exact mul_le_mul (le_abs_self _) hq hq0 (abs_nonneg _)
  · have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
    have hρ0 : 0 < ρ := by linarith
    have hρ2 : L₂ ≤ ρ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hρ
    have hρ5 : L₅ ≤ ρ := (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hρ
    have hρ6 : L₆ ≤ ρ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hρ
    have hq0 : 0 ≤ q := (norm_nonneg _).trans hv.norm
    have hsym := hK ρ ρ I hρ1 le_rfl
    have a1 := h5 ρ hρ5 I I.split (Z.splitSym ρ I) 1 B _ v' Y' q hsym.1 hB hB' (h6 ρ hρ6 ρ I B le_rfl hρe hB).1 (h6 ρ hρ6 ρ I _ le_rfl hρe hB').1 hY hv'
      (state_mono hv' fun w => subset_nbhd (Real.rpow_nonneg hρ0.le (1 / 4 : ℝ)) (B w))
    have a2 : ‖𝒞.op ρ (Reg.nbhd (ρ ^ (1 / 4 : ℝ)) B) (Z.splitSym ρ I) v' - 𝒞.op ρ (Reg.nbhd (ρ ^ (1 / 4 : ℝ)) B) (Z.splitSym ρ I) (T.evolF I 1 v)‖ ≤ (1 + D * ρ ^ (-(P.δ / 4))) * e := by
      rw [← map_sub]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (hnorm ρ hρ hρe I _ hB') he (norm_nonneg _) (add_nonneg zero_le_one (mul_nonneg hD (Real.rpow_nonneg hρ0.le _)))
    have a3 := h2 ρ hρ2 I B v Y' q 1 hB hY' (by simp) hv
    have hpow : ρ ^ (-((1 : ℕ) : ℝ)) = 1 / ρ := by rw [Nat.cast_one, Real.rpow_neg_one, one_div]
    rw [hpow] at a1
    have a1' : C₅ * 1 * q * (1 / ρ) ≤ 4 * |C₅| * (1 / ρ) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_one, mul_comm 4]
      exact mul_le_mul (le_abs_self _) hq hq0 (abs_nonneg _)
    have a3' : C₂ / ρ * q ≤ 4 * |C₂| * (1 / ρ) := by
      rw [div_mul_eq_mul_div, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [mul_comm 4]
      exact mul_le_mul (le_abs_self _) hq hq0 (abs_nonneg _)
    have a4 : (4 * |C₅| + 4 * |C₂|) * (1 / ρ) ≤ D / 2 / ρ := by
      rw [div_eq_mul_one_div (D / 2)]
      exact mul_le_mul_of_nonneg_right d25 (by positivity)
    have tri : ∀ a b b' d : T.Fam I.split, ‖a - d‖ ≤ ‖a - b‖ + ‖b - b'‖ + ‖b' - d‖ := fun a b b' d => by
      have : a - d = (a - b) + (b - b') + (b' - d) := by abel
      rw [this]
      exact norm_add₃_le
    refine (tri _ _ _ _).trans ((add_le_add (add_le_add (a1.trans a1') a2) (a3.trans a3')).trans ?_)
    linarith

/-- One cut of a tower. -/
noncomputable def cutOp (𝒞 : Calculus Em P) (Z : Cut) (L X : ℝ) {I : Idx} (B : Reg I) : T.Fam I →L[ℂ] T.Fam I.split := 𝒞.op (nextScale L X ^ 3) B (Z.splitSym (nextScale L X ^ 3) I)

/-- The scale of a cut. -/
theorem cut_scale {C₃ D r L₀ L X : ℝ} (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) {I : Idx} {B : Reg I} (hB : Ball X B) :
    ScaleFacts C₃ D P.δ r (nextScale L X) ∧ L₀ ≤ nextScale L X ∧ L₀ ≤ nextScale L X ^ 3 ∧ IsCell (nextScale L X ^ 3) B ∧ IsCell (nextScale L X ^ 3) (Reg.nbhd ((nextScale L X ^ 3) ^ (1 / 4 : ℝ)) B) := by
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hLx : L ≤ nextScale L X := le_nextScale hL1 X
  have hFx := hF _ (hL.trans hLx)
  have hXx : X ≤ Real.exp (nextScale L X ^ (1 / 100 : ℝ)) := by
    obtain ⟨j, hj, hj', -⟩ := nextScale_spec hL1 X
    rwa [← hj] at hj'
  have hroom := hFx.room
  have h1 : 0 ≤ (nextScale L X ^ 3) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [pow_nonneg (zero_le_one.trans hFx.one) 3]) _
  exact ⟨hFx, hL.trans hLx, (hL.trans hLx).trans (le_self_pow₀ hFx.one (by norm_num)), hB.isCell (by linarith), hB.nbhd.isCell (by linarith)⟩

theorem step_norm {C₃ D r L₀ L X : ℝ} (hK : CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) {I : Idx} {B : Reg I} (hB : Ball X B) :
    ‖cutOp 𝒞 Z L X B‖ ≤ 1 + 1 / (3 * Real.log (nextScale L X)) := by
  obtain ⟨h1, -, h2, h3, -⟩ := cut_scale hL₀ hF hL hB
  exact (hK.norm _ h2 h1.cube I B h3).trans (add_le_add le_rfl h1.norm)

theorem step_state {C₃ D r L₀ L X : ℝ} (hK : CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) {I : Idx} {B : Reg I} (hB : Ball X B) {k : ℕ} (hk : 2 ^ k * L < nextScale L X)
    {v : T.Fam I} (hv : TS Em P L (2 ^ k * L) X B v) : ∃ u, TS Em P L (2 ^ k * L) (C₃ * nextScale L X ^ 3) (splitReg C₃ (nextScale L X ^ 3) I) u ∧ ‖cutOp 𝒞 Z L X B v - u‖ ≤ D / 4 / nextScale L X ^ 3 := by
  obtain ⟨h1, hxL, h2, h3, -⟩ := cut_scale hL₀ hF hL hB
  have hL1 : 1 ≤ L := hL₀.trans hL
  obtain ⟨n1, n2, n3⟩ := next_facts hL1 h1 hk
  have hM1 : 1 ≤ 2 ^ k * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hL1
  have hFx' := hF _ (hL.trans (le_nextScale hL1 (C₃ * nextScale L X ^ 3)))
  have hY := P.m_pos.trans_le P.Y_large
  have hY2 : 0 ≤ P.Y / 2 := by linarith
  unfold cutOp
  set x := nextScale L X with hx
  set x' := nextScale L (C₃ * x ^ 3) with hx'
  have hv1 := hv.2 hk
  rw [← hx] at hv1
  have hlogρ : Real.log (x ^ 3) = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hG := Gf_one_le h1.log
  have hG0 : 0 < Gf x := by linarith [Gf_ge_one h1.log]
  have hG0' : 0 < Gf x' := by linarith [Gf_ge_one hFx'.log]
  have e1 := pot_end hG0 hG hY2
  obtain ⟨u, hs, hu⟩ := hK.state _ h2 I B v _ _ h3 (by rw [hlogρ]; linarith) (div_le_self (by norm_num) (Gf_ge_one h1.log)) hv1
  refine ⟨u, ?_, hu⟩
  rw [hlogρ] at hs
  have hsize : (1 + D * (x ^ 3) ^ (-(1 / 2) : ℝ)) * (4 / Gf x) ≤ (1 + 1 / (3 * Real.log x)) * (4 / Gf x) := mul_le_mul_of_nonneg_right (add_le_add le_rfl h1.size) (by positivity)
  have hrate : ∀ y : ℝ, 0 ≤ y → y ≤ x ^ 2 → 1 * y ^ (1 / 20 : ℝ) ≤ r * (x ^ 3) ^ (1 / 20 : ℝ) := fun y hy0 hy => by
    rw [one_mul]
    exact (Real.rpow_le_rpow hy0 hy (by norm_num)).trans h1.rate
  have hx2 : x ≤ x ^ 2 := le_self_pow₀ h1.one (by norm_num)
  have hx'1 := hFx'.one
  refine ⟨fun h' => state_weaken hs (hrate _ (by linarith) (hk.le.trans hx2)) e1 (hsize.trans (pot_end hG0 hG (by norm_num))), fun h' => ?_⟩
  have hs' := Gf_step h1.log hFx'.log (by linarith) (n3 h')
  refine state_weaken hs (hrate _ (by positivity) ?_) (pot_step hG0 hG0' hs' hY2) (hsize.trans (pot_step hG0 hG0' hs' (by norm_num)))
  calc x' ^ 3 ≤ x' ^ 4 := pow_le_pow_right₀ hx'1 (by norm_num)
    _ = (x' ^ 2) ^ 2 := by ring
    _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) (n3 h') 2

theorem step_evol {C₃ D r L₀ L X : ℝ} (hK : CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) {I : Idx} {B : Reg I} (hB : Ball X B) {M : ℝ} (hk : M < nextScale L X)
    {v v' : T.Fam I} (hv : TS Em P L M X B v) (hv' : TS Em P L M X B v') {e : ℝ} (he : ‖v' - T.evolF I 1 v‖ ≤ e) :
      ‖cutOp 𝒞 Z L X B v' - T.evolF I.split 1 (cutOp 𝒞 Z L X B v)‖ ≤ (1 + 1 / (3 * Real.log (nextScale L X))) * e + D / 2 / nextScale L X ^ 3 := by
  obtain ⟨h1, -, h2, h3, h4⟩ := cut_scale hL₀ hF hL hB
  have hY := P.m_pos.trans_le P.Y_large
  have hv1 := hv.2 hk
  have hv1' := hv'.2 hk
  unfold cutOp
  set x := nextScale L X with hx
  have hlogρ : Real.log (x ^ 3) = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hG := Gf_one_le h1.log
  have hG1 := Gf_ge_one h1.log
  have hG0 : 0 < Gf x := by linarith
  have e1 := pot_end hG0 hG (show 0 ≤ P.Y / 2 by linarith)
  refine (hK.evol _ h2 h1.cube I B v v' _ _ e h3 h4 ((div_le_self (by linarith) hG1).trans (by linarith)) (by rw [hlogρ]; linarith) (div_le_self (by norm_num) hG1) hv1 hv1' he).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl h1.norm) ((norm_nonneg _).trans he)) le_rfl

/-- **One step of the tower for two states.** -/
theorem step_pair {C₃ D r L₀ L X : ℝ} (hD : 0 ≤ D) (hK : CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) {I : Idx} {B : Reg I} (hB : Ball X B) {k : ℕ} (hk : 2 ^ k * L < nextScale L X)
    {u u' : T.Fam I} (hu : TS Em P L (2 ^ k * L) X B u) (hu' : TS Em P L (2 ^ k * L) X B u') {e : ℝ} (he : ‖u' - T.evolF I 1 u‖ ≤ e) :
    ∃ x x', TS Em P L (2 ^ k * L) (C₃ * nextScale L X ^ 3) (splitReg C₃ (nextScale L X ^ 3) I) x ∧ TS Em P L (2 ^ k * L) (C₃ * nextScale L X ^ 3) (splitReg C₃ (nextScale L X ^ 3) I) x' ∧
      ‖cutOp 𝒞 Z L X B u - x‖ ≤ D / nextScale L X ^ 3 ∧ ‖cutOp 𝒞 Z L X B u' - x'‖ ≤ D / nextScale L X ^ 3 ∧
        ‖x' - T.evolF I.split 1 x‖ ≤ (1 + 1 / (3 * Real.log (nextScale L X))) * e + D / nextScale L X ^ 3 := by
  obtain ⟨x, hx, hx1⟩ := step_state 𝒞 hK hL₀ hF hL hB hk hu
  obtain ⟨x', hx', hx1'⟩ := step_state 𝒞 hK hL₀ hF hL hB hk hu'
  have h1 := step_evol 𝒞 hK hL₀ hF hL hB hk hu hu' he
  have hρ : 0 ≤ D / nextScale L X ^ 3 := div_nonneg hD (pow_nonneg (by linarith [le_nextScale (hL₀.trans hL) X]) 3)
  have h2 : D / 4 / nextScale L X ^ 3 = D / nextScale L X ^ 3 / 4 := by ring
  have h3 : D / 2 / nextScale L X ^ 3 = D / nextScale L X ^ 3 / 2 := by ring
  rw [h2] at hx1 hx1'
  rw [h3] at h1
  generalize cutOp 𝒞 Z L X B u = a at *
  generalize cutOp 𝒞 Z L X B u' = a' at *
  refine ⟨x, x', hx, hx', hx1.trans (by linarith), hx1'.trans (by linarith), ?_⟩
  have h4 : x' - T.evolF I.split 1 x = -(a' - x') + (a' - T.evolF I.split 1 a) + T.evolF I.split 1 (a - x) := by rw [map_sub]; abel
  rw [h4]
  refine norm_add₃_le.trans ?_
  rw [norm_neg, evolF_norm]
  linarith

end

end Virial

end IsingCompleteness
