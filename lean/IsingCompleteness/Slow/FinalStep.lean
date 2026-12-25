-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalList

/-!
# One cut, and towers over an admissible list: norms, states and the evolution in time

`CutFacts` collects what `Slow/Split.lean` says about one splitting map at the scale `ρ`, with one power `ρ^{-a}` for all errors. `tower_facts` is the induction over an admissible list.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-- Every factor has a ball of radius `X`. -/
def InBalls {I : Idx} (X : ℝ) (B : Reg I) : Prop := ∀ w, ∃ z : I.ι w → Plane, B w ⊆ {x | dist x.2 (z x.1) ≤ X}

theorem InBalls.isCell {I : Idx} {X L : ℝ} {B : Reg I} (h : InBalls X B) (hX : X ≤ Real.exp (2 * L ^ (1 / 100 : ℝ))) : IsCell L B := fun w => by
  obtain ⟨z, hz⟩ := h w
  exact ⟨z, hz.trans fun x hx => le_trans hx hX⟩

theorem InBalls.nbhd {I : Idx} {X s : ℝ} {B : Reg I} (h : InBalls X B) : InBalls (X + s) (Reg.nbhd s B) := fun w => by
  obtain ⟨z, hz⟩ := h w
  refine ⟨z, ?_⟩
  rintro x ⟨y, hy, hxy⟩
  have h1 : dist y (z x.1) ≤ X := hz hy
  have := dist_triangle x.2 y (z x.1)
  change dist x.2 (z x.1) ≤ X + s
  linarith

theorem inBalls_split (C₃ L : ℝ) (I : Idx) : InBalls (C₃ * L) (splitReg C₃ L I) := fun x => ⟨fun f => (L * (x.2.2 f).1, L * (x.2.2 f).2), fun _ hy => hy⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- A state with a larger bound of the energies, a larger size, another scale and another rate. -/
theorem IsState.relax {I : Idx} {c L Y' q : ℝ} {B : Reg I} {v : T.Fam I} (h : IsState Em c L Y' q B v) {c' L' Y'' q' : ℝ} (hY : Y' ≤ Y'') (hq : q ≤ q')
    (he : c' * L' ^ (1 / 20 : ℝ) ≤ c * L ^ (1 / 20 : ℝ)) : IsState Em c' L' Y'' q' B v := by
  have hq0 : 0 ≤ q := (norm_nonneg v).trans h.norm
  have h1 : q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ q' * Real.exp (-(c' * L' ^ (1 / 20 : ℝ))) :=
    mul_le_mul hq (Real.exp_le_exp.2 (neg_le_neg he)) (Real.exp_pos _).le (hq0.trans hq)
  obtain ⟨u, hu, hu'⟩ := h.energy
  refine ⟨h.occupied, ⟨u, fun w g hg h0 => hu w g hg fun E hE => h0 E (le_trans (Set.mem_Iic.1 hE) hY), hu'.trans h1⟩, h.norm.trans hq, h.summable, h.tail.trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg hq0 (Real.exp_pos _).le) h1 2

/-- What we use about one splitting map at the scale `ρ`, for regions in balls of radius `X`. -/
structure CutFacts (𝒞 : Calculus Em P) (Z : Cut) (C₃ D a r ρ : ℝ) (I : Idx) (B : Reg I) : Prop where
  norm : ‖𝒞.op ρ B (Z.splitSym ρ I)‖ ≤ 1 + D * ρ ^ (-a)
  state : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v →
    (∃ u, IsState Em r ρ (Real.exp (1 / Real.log ρ) * Y') ((1 + D * ρ ^ (-a)) * q) (splitReg C₃ ρ I) u ∧ ‖𝒞.op ρ B (Z.splitSym ρ I) v - u‖ ≤ D * ρ ^ (-a) * q) ∧
      ‖v‖ ^ 2 - D * ρ ^ (-a) * q ^ 2 ≤ ‖𝒞.op ρ B (Z.splitSym ρ I) v‖ ^ 2
  evol : ∀ (v v' : T.Fam I) (Y' q e : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v → IsState Em 1 ρ Y' q B v' → ‖v' - T.evolF I 1 v‖ ≤ e →
    ‖𝒞.op ρ B (Z.splitSym ρ I) v' - T.evolF I.split 1 (𝒞.op ρ B (Z.splitSym ρ I) v)‖ ≤ (1 + D * ρ ^ (-a)) * e + D * ρ ^ (-a) * q

/-- Elementary conditions that hold for all large scales. -/
theorem exists_room (K : ℝ) : ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ρ ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) ∧ Real.exp (ρ ^ (1 / 300 : ℝ)) + ρ ^ (1 / 4 : ℝ) ≤ Real.exp (2 * ρ ^ (1 / 100 : ℝ)) ∧ K ≤ ρ ^ (1 / 40 : ℝ) := by
  obtain ⟨L₁, h1, hL₁⟩ := exists_scale_le_exp 1
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (y := (1 / 40 : ℝ)) (by norm_num)).eventually_ge_atTop K)
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (y := (1 / 100 : ℝ)) (by norm_num)).eventually_ge_atTop 1)
  refine ⟨max 3 (max L₁ (max L₂ L₃)), le_max_left _ _, fun ρ hρ => ?_⟩
  have hρ3 : 3 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ1 : L₁ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρ2 : L₂ ≤ ρ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hρ
  have hρ4 : L₃ ≤ ρ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hρ
  have a1 := hL₁ ρ hρ1
  rw [one_mul] at a1
  refine ⟨a1, ?_, hL₂ ρ hρ2⟩
  have hge : (1 : ℝ) ≤ ρ := by linarith
  have a2 : ρ ^ (1 / 300 : ℝ) ≤ ρ ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
  have a3 : ρ ^ (1 / 4 : ℝ) ≤ ρ := by
    calc ρ ^ (1 / 4 : ℝ) ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
      _ = ρ := Real.rpow_one ρ
  have a4 : 2 ≤ Real.exp (ρ ^ (1 / 100 : ℝ)) := by
    have := Real.add_one_le_exp (ρ ^ (1 / 100 : ℝ))
    linarith [hL₃ ρ hρ4]
  have a5 : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
  rw [a5]
  have a6 := Real.exp_le_exp.2 a2
  nlinarith

/-- **One cut.** -/
theorem exists_cutFacts (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : ∃ D r L₀ : ℝ, 0 ≤ D ∧ 0 < r ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
    CutFacts 𝒞 Z C₃ D (P.δ / 4) r ρ I B := by
  obtain ⟨K, hK⟩ := splitSym_isSym h
  obtain ⟨r, hr, hst⟩ := split_state 𝒞 h C₃ hC₃ 1 one_pos
  obtain ⟨C₁, L₁, h1⟩ := hst 1
  obtain ⟨C₂, L₂, h2⟩ := split_evol 𝒞 h 1 one_pos
  obtain ⟨C₄, L₄, h4⟩ := 𝒞.norm_le K
  obtain ⟨C₅, L₅, h5⟩ := 𝒞.region K 1 one_pos 1
  obtain ⟨L₆, h6⟩ := splitSym_tame h 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₇, h73, h7⟩ := exists_room 1
  let D : ℝ := |C₁| + |C₂| + |C₄| + |C₅|
  have hD : 0 ≤ D := by positivity
  refine ⟨D, r, max L₇ (max (max L₁ L₂) (max (max L₄ L₅) L₆)), hD, hr, h73.trans (le_max_left _ _), fun ρ hρ I B X hB hX => ?_⟩
  have b := (le_max_right L₇ (max (max L₁ L₂) (max (max L₄ L₅) L₆))).trans hρ
  have b1 : L₁ ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans b
  have b2 : L₂ ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans b
  have b4 : L₄ ≤ ρ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans b
  have b5 : L₅ ≤ ρ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans b
  have b6 : L₆ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans b
  have b7 : L₇ ≤ ρ := (le_max_left _ _).trans hρ
  have hρ3 : 3 ≤ ρ := h73.trans b7
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨e1, e2, -⟩ := h7 ρ b7
  have hq0 : 0 ≤ ρ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hρ0.le _
  have hcell : IsCell ρ B := hB.isCell (by linarith)
  have hcell' : IsCell ρ (Reg.nbhd (ρ ^ (1 / 4 : ℝ)) B) := hB.nbhd.isCell (by linarith)
  have hsym := hK ρ ρ I hρ1 le_rfl
  have hδ := P.δ_pos
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have := one_le_pow₀ (n := 4) (by linarith : 1 ≤ 1 + P.Y / P.m)
      linarith
    nlinarith
  set x := ρ ^ (-(P.δ / 4)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hρ0.le _
  have p1 : ρ ^ (-((1 : ℕ) : ℝ)) ≤ x := Real.rpow_le_rpow_of_exponent_le hρ1 (by push_cast; linarith)
  have p2 : ρ ^ (-(1 / 2) : ℝ) ≤ x := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have p10 : 0 ≤ ρ ^ (-((1 : ℕ) : ℝ)) := Real.rpow_nonneg hρ0.le _
  have p20 : 0 ≤ ρ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hρ0.le _
  have d1 : |C₁| ≤ D := by simp only [D]; linarith [abs_nonneg C₂, abs_nonneg C₄, abs_nonneg C₅]
  have d4 : |C₄| ≤ D := by simp only [D]; linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₅]
  have d25 : |C₂| + |C₅| ≤ D := by simp only [D]; linarith [abs_nonneg C₁, abs_nonneg C₄]
  have hlog : 0 < Real.log ρ := Real.log_pos (by linarith)
  have hexp : 1 + 1 / Real.log ρ ≤ Real.exp (1 / Real.log ρ) := by linarith [Real.add_one_le_exp (1 / Real.log ρ)]
  have hnorm : ∀ B' : Reg I, IsCell ρ B' → ‖𝒞.op ρ B' (Z.splitSym ρ I)‖ ≤ 1 + D * x := fun B' hB' => by
    refine (h4 ρ b4 I I.split (Z.splitSym ρ I) 1 1 B' hsym.1 hB' (h6 ρ b6 ρ I B' le_rfl e1 hB').1 hsym.2.2.1).trans ?_
    rw [mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((le_abs_self _).trans d4) hx0)
  refine ⟨hnorm B hcell, fun v Y' q hY' hY hv => ?_, fun v v' Y' q e hY' hY hv hv' he => ?_⟩
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    have hE : (1 + 1 / Real.log ρ) * Y' ≤ Real.exp (1 / Real.log ρ) * Y' := mul_le_mul_of_nonneg_right hexp hY'
    obtain ⟨⟨u, hu, hu'⟩, hn⟩ := h1 ρ b1 I B v Y' q hcell (hE.trans hY) hv
    refine ⟨⟨u, IsState.relax hu hE ?_ le_rfl, hu'.trans ?_⟩, ?_⟩
    · refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hq
      exact mul_le_mul ((le_abs_self _).trans d1) p2 p20 hD
    · calc C₁ * q * ρ ^ (-((1 : ℕ) : ℝ)) ≤ D * q * x := mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans d1) hq) p1 p10 (mul_nonneg hD hq)
        _ = _ := by ring
    · have h8 := (abs_le.1 hn).1
      have h9 : C₁ * ρ ^ (-(1 / 2) : ℝ) * q ^ 2 ≤ D * x * q ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul ((le_abs_self _).trans d1) p2 p20 hD) (sq_nonneg q)
      linarith
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    have hE : (1 + 1 / Real.log ρ) * Y' ≤ P.Y := (mul_le_mul_of_nonneg_right hexp hY').trans hY
    have hYY : Y' ≤ P.Y := le_trans (le_mul_of_one_le_left hY' (by linarith [one_div_pos.2 hlog])) hE
    have a1 := h5 ρ b5 I I.split (Z.splitSym ρ I) 1 B _ v' Y' q hsym.1 hcell hcell' (h6 ρ b6 ρ I B le_rfl e1 hcell).1 (h6 ρ b6 ρ I _ le_rfl e1 hcell').1 hYY hv'
      (hv'.widen (fun w y hy => ⟨y.2, hy, by rw [dist_self]; exact hq0⟩) hv'.norm le_rfl)
    have a2 : ‖𝒞.op ρ (Reg.nbhd (ρ ^ (1 / 4 : ℝ)) B) (Z.splitSym ρ I) v' - 𝒞.op ρ (Reg.nbhd (ρ ^ (1 / 4 : ℝ)) B) (Z.splitSym ρ I) (T.evolF I 1 v)‖ ≤ (1 + D * x) * e := by
      rw [← map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hnorm _ hcell') he (norm_nonneg _) (by positivity))
    have a3 := h2 ρ b2 I B v Y' q 1 hcell hE (by simp) hv
    have hinv : C₂ / ρ * q ≤ |C₂| * x * q := by
      refine mul_le_mul_of_nonneg_right ?_ hq
      have : ρ ^ (-((1 : ℕ) : ℝ)) = 1 / ρ := by rw [Nat.cast_one, Real.rpow_neg_one, one_div]
      rw [div_eq_mul_one_div, ← this]
      exact mul_le_mul (le_abs_self _) p1 p10 (abs_nonneg _)
    have hreg : C₅ * 1 * q * ρ ^ (-((1 : ℕ) : ℝ)) ≤ |C₅| * x * q := by
      calc _ = C₅ * ρ ^ (-((1 : ℕ) : ℝ)) * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) p1 p10 (abs_nonneg _)) hq
    have tri : ∀ p1 p2 p3 p4 : T.Fam I.split, ‖p1 - p4‖ ≤ ‖p1 - p2‖ + ‖p2 - p3‖ + ‖p3 - p4‖ := fun p1 p2 p3 p4 => by
      have : p1 - p4 = (p1 - p2) + (p2 - p3) + (p3 - p4) := by abel
      rw [this]; exact norm_add₃_le
    refine (tri _ _ _ _).trans ((add_le_add (add_le_add (a1.trans hreg) a2) (a3.trans hinv)).trans ?_)
    have h8 : (|C₂| + |C₅|) * x * q ≤ D * x * q := by gcongr
    linarith

end

end IsingCompleteness.Fin6
