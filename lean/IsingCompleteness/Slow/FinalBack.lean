-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalNorms

/-!
# The way back

`Calculus.back` is the product of the adjoint splitting maps of a tower `W`, in the opposite order; we write `W⁺` for it. It is a bounded operator on ALL families, it is an inverse of the tower on states (`W⁺ W v ≈ v`), and it is the adjoint of the tower tested with a state: `⟨y, W v⟩ ≈ ⟨W⁺ y, v⟩` for every family `y`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {P : CalcParam}

/-- The facts about a map hold with a larger bound of the errors. -/
theorem MapFacts.mono_err {M E Λ top : ℝ} {I J : Idx} {B : Reg I} {B' : Reg J} {A : T.Fam I →L[ℂ] T.Fam J} (h : MapFacts Em P M E Λ top B B' A) (hE : 0 ≤ E) {E' : ℝ} (hE' : E ≤ E') : MapFacts Em P M E' Λ top B B' A := by
  have h1 : Real.exp E ≤ Real.exp E' := Real.exp_le_exp.2 hE'
  have h2 : Real.exp (4 * E) ≤ Real.exp (4 * E') := Real.exp_le_exp.2 (by linarith)
  have h0 : 0 ≤ E' := hE.trans hE'
  refine ⟨h.norm.trans h1, fun v Y' q hY' hY hv => ?_, fun v Y' q hY' hY hv => ?_, fun v v' Y' q e hY' hY hv hv' he => ?_⟩
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    obtain ⟨u, hu, hu'⟩ := h.state v Y' q hY' hY hv
    exact ⟨u, IsState.relax hu le_rfl (mul_le_mul_of_nonneg_right h1 hq) le_rfl, hu'.trans (mul_le_mul_of_nonneg_right (mul_le_mul hE' h1 (Real.exp_pos _).le h0) hq)⟩
  · have h3 : 10 * E * Real.exp (4 * E) * q ^ 2 ≤ 10 * E' * Real.exp (4 * E') * q ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by linarith)) (sq_nonneg q)
    linarith [h.lower v Y' q hY' hY hv]
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    have he0 : 0 ≤ e := (norm_nonneg _).trans he
    have h3 : e + 5 * E * q ≤ e + 5 * E' * q := by gcongr
    exact (h.evol v v' Y' q e hY' hY hv hv' he).trans (mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le)

/-- What we use about the adjoint `A⁺` of one splitting map `A`. -/
structure CutBack (Em : T.Embedding ω) (P : CalcParam) (x ρ : ℝ) {I : Idx} (B : Reg I) (A : T.Fam I →L[ℂ] T.Fam I.split) (A' : T.Fam I.split →L[ℂ] T.Fam I) : Prop where
  norm : ‖A'‖ ≤ 1 + x
  inv : ∀ (v : T.Fam I) (Y' q : ℝ), Y' ≤ P.Y → IsState Em 1 ρ Y' q B v → ‖A' (A v) - v‖ ≤ x * q
  adj : ∀ (v : T.Fam I) (Y' q : ℝ), Y' ≤ P.Y → IsState Em 1 ρ Y' q B v → ∀ y : T.Fam I.split, ‖⟪y, A v⟫_ℂ - ⟪A' y, v⟫_ℂ‖ ≤ x * q * ‖y‖

/-- **The adjoint of one cut.** -/
theorem exists_cutBack (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 3 ≤ L₀ ∧ ∀ ρ ≥ L₀, ∀ (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → X ≤ Real.exp (ρ ^ (1 / 300 : ℝ)) →
    CutBack Em P (D * ρ ^ (-(P.δ / 4))) ρ B (𝒞.op ρ B (Z.splitSym ρ I)) (𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj) := by
  obtain ⟨K, hK⟩ := splitSym_isSym h
  obtain ⟨Ca, La, hadj⟩ := 𝒞.adj K 1 one_pos
  obtain ⟨Cc, Lc, hcomp⟩ := 𝒞.comp K 1 one_pos
  obtain ⟨Cn, Ln, hnorm⟩ := 𝒞.norm_le K
  obtain ⟨Cu, Lu, hunit⟩ := 𝒞.unit 1 one_pos 1
  obtain ⟨Le, hLe1, hLe⟩ := exists_scale_le_exp (3 * |𝒞.r₀| + 1)
  obtain ⟨Lr, hLr3, hroom⟩ := exists_room 1
  have hr0 := 𝒞.r₀_pos
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, h.sep, h.c_le]
  refine ⟨|Ca| + |Cc| + |Cn| + |Cu|, max Lr (max (max (max La Lc) (max Ln Lu)) (max Le |C₃|)), by positivity, hLr3.trans (le_max_left _ _), fun ρ hρ I B X hB hX => ?_⟩
  have br : Lr ≤ ρ := (le_max_left _ _).trans hρ
  have b := (le_max_right _ _).trans hρ
  have ba : La ≤ ρ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans b
  have bc : Lc ≤ ρ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans b
  have bn : Ln ≤ ρ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans b
  have bu : Lu ≤ ρ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans b
  have be : Le ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans b
  have b3 : |C₃| ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans b
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨e1, e2, -⟩ := hroom ρ br
  have hcell : IsCell ρ B := hB.isCell (by linarith [Real.rpow_nonneg hρ0.le (1 / 4)])
  have hcell₃ : IsCell ρ (splitReg C₃ ρ I) := (inBalls_split C₃ ρ I).isCell (by
    have e3 : Real.exp (2 * ρ ^ (1 / 100 : ℝ)) = Real.exp (ρ ^ (1 / 100 : ℝ)) * Real.exp (ρ ^ (1 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    rw [e3]
    exact mul_le_mul (((le_abs_self _).trans b3).trans e1) e1 hρ0.le (Real.exp_pos _).le)
  obtain ⟨hsym, hsyma, hsup, hsupa⟩ := hK ρ ρ I hρ1 le_rfl
  set B' : Reg I.split := adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ with hB'
  have hcell' : IsCell ρ B' := hcell₃.mono fun x => Set.inter_subset_left
  have hta : Tame P 𝒞.r₀ ρ B' (Z.splitSym ρ I).adj := by
    refine tame_adj (s := 2 * (𝒞.r₀ * ρ)) (fun w x n o t l h0 => ⟨(lab_of_ne h0).choose, (lab_of_ne h0).choose_spec.1⟩) B hcell ?_ B' fun x => Set.inter_subset_right
    have h2 := hLe ρ be
    rw [abs_of_pos hr0] at h2
    exact cell_room hρ1 h2
  have hreach : ∀ w x n o t l, Room P.m P.Y (1 / 6) l → Z.splitSym ρ I w x n o t l ≠ 0 → InReg (nbhd (𝒞.r₀ * ρ) (B w)) o l → ∀ i, nbhd (𝒞.r₀ * ρ) {(t i, toPlane (l i).2.2)} ⊆ B' x := fun w x n o t l hl h0 hin i =>
    reach h.farH hρ0 le_rfl hr0.le hr1 hC₃ B hl h0 hin i
  -- the powers
  set x := ρ ^ (-(P.δ / 4)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg hρ0.le _
  have hδ1 : P.δ ≤ 1 := by
    have h8 := P.δ_small
    have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
      have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
      have := one_le_pow₀ (n := 4) (by linarith : 1 ≤ 1 + P.Y / P.m)
      linarith
    nlinarith [P.δ_pos]
  have p2 : ρ ^ (-(1 / 2) : ℝ) ≤ x := Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have p20 : 0 ≤ ρ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hρ0.le _
  have p1 : ρ ^ (-((1 : ℕ) : ℝ)) ≤ x := Real.rpow_le_rpow_of_exponent_le hρ1 (by push_cast; linarith)
  have p10 : 0 ≤ ρ ^ (-((1 : ℕ) : ℝ)) := Real.rpow_nonneg hρ0.le _
  refine ⟨?_, fun v Y' q hY hv => ?_, fun v Y' q hY hv y => ?_⟩
  · refine (hnorm ρ bn I.split I (Z.splitSym ρ I).adj 1 1 B' hsyma hcell' hta hsupa).trans (add_le_add le_rfl ?_)
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith [abs_nonneg Ca, abs_nonneg Cc, abs_nonneg Cu])) hx0
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    have k1 := hcomp ρ bc I I.split I (Z.splitSym ρ I) (Z.splitSym ρ I).adj 1 1 B B' v Y' q hsym hsyma hcell hcell' hY hv hreach hta
    have e3 : (Z.splitSym ρ I).adj.comp (Z.splitSym ρ I) = Sym.diag fun _ _ _ _ => 1 := by
      have e4 : (Sym.diag fun _ _ _ _ => (1 : ℂ)).comp (Z.splitSym ρ I) = Z.splitSym ρ I := by
        funext w z n o t l
        rw [diag_comp (fun _ _ => 1) (Z.splitSym ρ I) w z o t l fun h0 => (lab_of_ne h0).choose_spec.2.1, one_mul]
      have e5 := splitSym_adj_comp_fun Z hρ0 I fun _ _ => (1 : ℂ)
      rw [e4] at e5
      exact e5
    rw [e3] at k1
    have k2 := hunit ρ bu I B v Y' q hcell hY hv
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add k1 k2).trans ?_)
    have s1 : Cc * 1 * 1 * q * ρ ^ (-(1 / 2) : ℝ) ≤ |Cc| * x * q := by
      calc _ = Cc * ρ ^ (-(1 / 2) : ℝ) * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) p2 p20 (abs_nonneg _)) hq
    have s2 : Cu * q * ρ ^ (-((1 : ℕ) : ℝ)) ≤ |Cu| * x * q := by
      calc _ = Cu * ρ ^ (-((1 : ℕ) : ℝ)) * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) p1 p10 (abs_nonneg _)) hq
    have s3 : 0 ≤ (|Ca| + |Cn|) * x * q := by positivity
    refine (add_le_add s1 s2).trans ?_
    have s5 : (|Ca| + |Cc| + |Cn| + |Cu|) * x * q = |Cc| * x * q + |Cu| * x * q + (|Ca| + |Cn|) * x * q := by ring
    rw [s5]
    linarith
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    refine (hadj ρ ba I I.split (Z.splitSym ρ I) 1 B B' v y Y' q hsym hcell hcell' hY hv hreach hta).trans ?_
    have s1 : Ca * 1 * q * ‖y‖ * ρ ^ (-(1 / 2) : ℝ) ≤ |Ca| * x * (q * ‖y‖) := by
      calc _ = Ca * ρ ^ (-(1 / 2) : ℝ) * (q * ‖y‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) p2 p20 (abs_nonneg _)) (by positivity)
    have s2 : 0 ≤ (|Cc| + |Cn| + |Cu|) * x * (q * ‖y‖) := by positivity
    linarith

/-- **The adjoint tower** `W⁺`. -/
noncomputable def _root_.IsingCompleteness.Calculus.back (𝒞 : Calculus Em P) (Z : Cut) (C₃ : ℝ) : ∀ (ρs : List ℝ) (I : Idx) (B : Reg I), T.Fam (𝒞.tower Z C₃ ρs I B).J →L[ℂ] T.Fam I
  | [], I, _ => ContinuousLinearMap.id ℂ (T.Fam I)
  | ρ :: rest, I, B => (𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj).comp (Calculus.back 𝒞 Z C₃ rest I.split (splitReg C₃ ρ I))

/-- What we use about `W⁺`. -/
structure BackFacts (Em : T.Embedding ω) (P : CalcParam) (E Λ top : ℝ) {I J : Idx} (B : Reg I) (W : T.Fam I →L[ℂ] T.Fam J) (W' : T.Fam J →L[ℂ] T.Fam I) : Prop where
  norm : ‖W'‖ ≤ Real.exp E
  inv : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp Λ * Y' ≤ P.Y → IsState Em 1 top Y' q B v → ‖W' (W v) - v‖ ≤ 5 * E * Real.exp (4 * E) * q
  adj : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp Λ * Y' ≤ P.Y → IsState Em 1 top Y' q B v → ∀ y : T.Fam J, ‖⟪y, W v⟫_ℂ - ⟪W' y, v⟫_ℂ‖ ≤ 5 * E * Real.exp (4 * E) * q * ‖y‖

/-- The arithmetic of the induction, for the inverse and for the adjoint. -/
theorem back_arith {x E q : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hq : 0 ≤ q) :
    (1 + x) * (5 * E * Real.exp (4 * E) * ((1 + x) * q)) + (1 + x) * Real.exp E * (Real.exp E * (x * q)) + (1 + x) * (x * q) + x * q ≤ 5 * (x + E) * Real.exp (4 * (x + E)) * q := by
  have hA : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hA1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hW1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have e1 : Real.exp (4 * (x + E)) = Real.exp x ^ 4 * Real.exp E ^ 4 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have e2 : Real.exp (4 * E) = Real.exp E ^ 4 := by rw [← Real.exp_nat_mul]; congr 1
  rw [e1, e2]
  set A := Real.exp x
  set W := Real.exp E
  have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA1
  have hW4 : 1 ≤ W ^ 4 := one_le_pow₀ hW1
  have hA0 : 0 ≤ A ^ 4 := by linarith
  have hW0 : 0 ≤ W ^ 4 := by linarith
  have a1 : 1 + x ≤ A ^ 4 := hA.trans (le_self_pow₀ hA1 (by norm_num))
  have a2 : (1 + x) ^ 2 ≤ A ^ 4 := (pow_le_pow_left₀ (by linarith) hA 2).trans (pow_le_pow_right₀ hA1 (by norm_num))
  have a3 : W * W ≤ W ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ hW1 (by norm_num)
  have t1 : (1 + x) * (5 * E * W ^ 4 * ((1 + x) * q)) ≤ 5 * E * (A ^ 4 * W ^ 4) * q := by
    calc _ = 5 * E * ((1 + x) ^ 2 * W ^ 4) * q := by ring
      _ ≤ _ := by gcongr
  have t2 : (1 + x) * W * (W * (x * q)) ≤ x * (A ^ 4 * W ^ 4) * q := by
    calc _ = x * ((1 + x) * (W * W)) * q := by ring
      _ ≤ _ := by gcongr
  have t3 : (1 + x) * (x * q) ≤ x * (A ^ 4 * W ^ 4) * q := by
    calc _ = x * ((1 + x) * 1) * q := by ring
      _ ≤ _ := by gcongr
  have t4 : x * q ≤ x * (A ^ 4 * W ^ 4) * q := by
    calc _ = x * (1 * 1) * q := by ring
      _ ≤ _ := by gcongr
  have t5 : 0 ≤ x * (A ^ 4 * W ^ 4) * q := by positivity
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ ≤ _ := by linarith

/-- One more cut at the beginning. -/
theorem back_cons {M x r ρ E Λ top C₃ : ℝ} {I J : Idx} {B : Reg I} {B' : Reg J} {A : T.Fam I →L[ℂ] T.Fam I.split} {A' : T.Fam I.split →L[ℂ] T.Fam I} (hx0 : 0 ≤ x) (hE : 0 ≤ E) (hΛ : 0 ≤ Λ) (hlog : 0 ≤ 1 / Real.log ρ)
    (hstate : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v →
      ∃ u, IsState Em r ρ (Real.exp (1 / Real.log ρ) * Y') ((1 + x) * q) (splitReg C₃ ρ I) u ∧ ‖A v - u‖ ≤ x * q)
    (hA' : CutBack Em P x ρ B A A') (htop : top ^ (1 / 20 : ℝ) ≤ r * ρ ^ (1 / 20 : ℝ)) {R : T.Fam I.split →L[ℂ] T.Fam J} {R' : T.Fam J →L[ℂ] T.Fam I.split} (hR : MapFacts Em P M E Λ top (splitReg C₃ ρ I) B' R)
    (ih : BackFacts Em P E Λ top (splitReg C₃ ρ I) R R') : BackFacts Em P (x + E) (1 / Real.log ρ + Λ) ρ B (R.comp A) (A'.comp R') := by
  have hle : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hEp := Real.exp_pos E
  have hΛ1 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have step : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ + Λ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v → 0 ≤ Real.exp (1 / Real.log ρ) * Y' ∧ Real.exp Λ * (Real.exp (1 / Real.log ρ) * Y') ≤ P.Y ∧ Y' ≤ P.Y ∧
      ∃ u, IsState Em 1 top (Real.exp (1 / Real.log ρ) * Y') ((1 + x) * q) (splitReg C₃ ρ I) u ∧ ‖A v - u‖ ≤ x * q := by
    intro v Y' q hY' hY hv
    have h1 : 0 ≤ Real.exp (1 / Real.log ρ) * Y' := mul_nonneg (Real.exp_pos _).le hY'
    have h2 : Real.exp Λ * (Real.exp (1 / Real.log ρ) * Y') ≤ P.Y := by rw [← mul_assoc, ← Real.exp_add, add_comm Λ]; exact hY
    have h3 : Real.exp (1 / Real.log ρ) * Y' ≤ P.Y := (le_mul_of_one_le_left h1 hΛ1).trans h2
    obtain ⟨u, hu, hu'⟩ := hstate v Y' q hY' h3 hv
    exact ⟨h1, h2, (le_mul_of_one_le_left hY' (Real.one_le_exp hlog)).trans h3, u, IsState.relax hu le_rfl le_rfl (by rw [one_mul]; exact htop), hu'⟩
  have hAm : ∀ (p : T.Fam I.split) (d : ℝ), ‖p‖ ≤ d → ‖A' p‖ ≤ (1 + x) * d := fun p d hd => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA'.norm hd (norm_nonneg _) (by linarith))
  have hRm : ∀ (p : T.Fam I.split) (d : ℝ), ‖p‖ ≤ d → ‖R p‖ ≤ Real.exp E * d := fun p d hd => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hR.norm hd (norm_nonneg _) hEp.le)
  have hRm' : ∀ (p : T.Fam J) (d : ℝ), ‖p‖ ≤ d → ‖R' p‖ ≤ Real.exp E * d := fun p d hd => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ih.norm hd (norm_nonneg _) hEp.le)
  refine ⟨?_, fun v Y' q hY' hY hv => ?_, fun v Y' q hY' hY hv y => ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul (hA'.norm.trans hle) ih.norm (norm_nonneg _) (Real.exp_pos _).le
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    obtain ⟨h1, h2, h3, u, hu, hu'⟩ := step v Y' q hY' hY hv
    have k1 := ih.inv u _ _ h1 h2 hu
    have k2 := hA'.inv v Y' q h3 hv
    change ‖A' (R' (R (A v))) - v‖ ≤ _
    have e1 : A' (R' (R (A v))) - v = A' (R' (R u) - u) + A' (R' (R (A v - u))) + -(A' (A v - u)) + (A' (A v) - v) := by simp only [map_sub]; abel
    rw [e1]
    have n1 := hAm _ _ k1
    have n2 := hAm _ _ (hRm' _ _ (hRm _ _ hu'))
    have n3 := hAm _ _ hu'
    refine le_trans ?_ (back_arith hx0 hE hq)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 ?_)) (by rw [norm_neg]; exact n3))) k2)
    exact n2.trans_eq (by ring)
  · have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
    obtain ⟨h1, h2, h3, u, hu, hu'⟩ := step v Y' q hY' hY hv
    have k1 := ih.adj u _ _ h1 h2 hu y
    have k2 := hA'.adj v Y' q h3 hv (R' y)
    have hR'y : ‖R' y‖ ≤ Real.exp E * ‖y‖ := ContinuousLinearMap.le_of_opNorm_le _ ih.norm y
    change ‖⟪y, R (A v)⟫_ℂ - ⟪A' (R' y), v⟫_ℂ‖ ≤ _
    have e1 : ⟪y, R (A v)⟫_ℂ - ⟪A' (R' y), v⟫_ℂ = ⟪y, R (A v - u)⟫_ℂ + (⟪y, R u⟫_ℂ - ⟪R' y, u⟫_ℂ) + -⟪R' y, A v - u⟫_ℂ + (⟪R' y, A v⟫_ℂ - ⟪A' (R' y), v⟫_ℂ) := by
      simp only [map_sub, inner_sub_right]; ring
    rw [e1]
    have n1 : ‖⟪y, R (A v - u)⟫_ℂ‖ ≤ Real.exp E * (x * q) * ‖y‖ := (norm_inner_le_norm _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hRm _ _ hu') (norm_nonneg _))
    have n3 : ‖⟪R' y, A v - u⟫_ℂ‖ ≤ Real.exp E * (x * q) * ‖y‖ := by
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul hR'y hu' (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have n4 : x * q * ‖R' y‖ ≤ Real.exp E * (x * q) * ‖y‖ := by
      calc _ ≤ x * q * (Real.exp E * ‖y‖) := by gcongr
        _ = _ := by ring
    have n5 : ‖⟪y, R (A v - u)⟫_ℂ + (⟪y, R u⟫_ℂ - ⟪R' y, u⟫_ℂ) + -⟪R' y, A v - u⟫_ℂ + (⟪R' y, A v⟫_ℂ - ⟪A' (R' y), v⟫_ℂ)‖ ≤
        (3 * (Real.exp E * (x * q)) + 5 * E * Real.exp (4 * E) * ((1 + x) * q)) * ‖y‖ := by
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 k1)) ((norm_neg _).trans_le n3))) (k2.trans n4)).trans_eq ?_)
      ring
    refine n5.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    -- the arithmetic
    have hA1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
    have hW1 : 1 ≤ Real.exp E := Real.one_le_exp hE
    have e3 : Real.exp (4 * (x + E)) = Real.exp x ^ 4 * Real.exp E ^ 4 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (4 * E) = Real.exp E ^ 4 := by rw [← Real.exp_nat_mul]; congr 1
    rw [e3, e2]
    have a1 : 1 + x ≤ Real.exp x ^ 4 := hle.trans (le_self_pow₀ hA1 (by norm_num))
    have a2 : Real.exp E ≤ Real.exp E ^ 4 := le_self_pow₀ hW1 (by norm_num)
    have a4 : 1 ≤ Real.exp x ^ 4 := one_le_pow₀ hA1
    have t1 : Real.exp E * (x * q) ≤ x * (Real.exp x ^ 4 * Real.exp E ^ 4) * q := by
      calc _ = x * (1 * Real.exp E) * q := by ring
        _ ≤ _ := by gcongr
    have t2 : 5 * E * Real.exp E ^ 4 * ((1 + x) * q) ≤ 5 * E * (Real.exp x ^ 4 * Real.exp E ^ 4) * q := by
      calc _ = 5 * E * ((1 + x) * Real.exp E ^ 4) * q := by ring
        _ ≤ _ := by gcongr
    have t3 : 0 ≤ x * (Real.exp x ^ 4 * Real.exp E ^ 4) * q := by positivity
    linarith

theorem back_nil (P : CalcParam) (M : ℝ) {I : Idx} (B : Reg I) : BackFacts Em P 0 0 M B (ContinuousLinearMap.id ℂ (T.Fam I)) (ContinuousLinearMap.id ℂ (T.Fam I)) where
  norm := by rw [Real.exp_zero]; exact ContinuousLinearMap.norm_id_le
  inv v Y' q _ _ _ := by
    change ‖v - v‖ ≤ _
    rw [sub_self, norm_zero, mul_zero, zero_mul, zero_mul]
  adj v Y' q _ _ _ y := by
    change ‖⟪y, v⟫_ℂ - ⟪y, v⟫_ℂ‖ ≤ _
    rw [sub_self, norm_zero, mul_zero, zero_mul, zero_mul, zero_mul]

/-- **The adjoint tower over an admissible list.** -/
theorem tower_back (𝒞 : Calculus Em P) {Z : Cut} {c C : ℝ} (h : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 3 ≤ L₀ ∧ ∀ M ≥ L₀, ∀ (ρs : List ℝ) (I : Idx) (B : Reg I) (X : ℝ), InBalls X B → Adm C₃ M ρs X →
    BackFacts Em P (D * errS (P.δ / 4) ρs) (logS ρs) (topS M ρs) B (𝒞.tower Z C₃ ρs I B).map (𝒞.back Z C₃ ρs I B) := by
  obtain ⟨D₁, r, L₁, hD₁, hr, hL₁, h1⟩ := exists_cutFacts 𝒞 h hC₃
  obtain ⟨D₂, L₂, hD₂, hL₂, h2⟩ := tower_facts 𝒞 h hC₃
  obtain ⟨D₃, L₃, hD₃, hL₃, h3⟩ := exists_cutBack 𝒞 h hC₃
  obtain ⟨L₄, hL₄, h4⟩ := exists_room r⁻¹
  obtain ⟨L₆, hL₆, h6⟩ := logS_le
  let D : ℝ := D₁ + D₂ + D₃
  have hD : 0 ≤ D := by positivity
  refine ⟨D, max (max L₁ L₂) (max L₃ (max L₄ L₆)), hD, hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun M hM ρs => ?_⟩
  have b1 : L₁ ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have b2 : L₂ ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have b3 : L₃ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have b4 : L₄ ≤ M := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have b6 : L₆ ≤ M := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM0 : 1 ≤ M := by linarith
  have hMsq : M ≤ M ^ 2 := le_self_pow₀ hM0 (by norm_num)
  induction ρs with
  | nil =>
    intro I B X hB hadm
    have e1 : D * errS (P.δ / 4) [] = 0 := by simp [errS]
    have e2 : logS [] = 0 := by simp [logS]
    rw [e1, e2]
    exact back_nil P M B
  | cons ρ rest ih =>
    intro I B X hB hadm
    obtain ⟨a1, a2, a3, a4⟩ := hadm
    have hρM : M ≤ ρ := hMsq.trans a1
    have hρ0 : 0 < ρ := by linarith
    have htop0 : 0 ≤ topS M rest := topS_nonneg hM0 a4
    have htop : topS M rest ^ 2 ≤ ρ := by
      rcases rest with _ | ⟨σ, r'⟩
      · exact a1
      · exact a2 σ List.mem_cons_self
    have htop' : topS M rest ^ (1 / 20 : ℝ) ≤ r * ρ ^ (1 / 20 : ℝ) := by
      have e1 : topS M rest ^ (1 / 20 : ℝ) = (topS M rest ^ 2) ^ (1 / 40 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul htop0]; norm_num
      have e2 : ρ ^ (1 / 20 : ℝ) = ρ ^ (1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hρ0]; norm_num
      have e3 := (h4 ρ (b4.trans hρM)).2.2
      have e4 : 0 ≤ ρ ^ (1 / 40 : ℝ) := Real.rpow_nonneg hρ0.le _
      have e5 : 1 ≤ r * ρ ^ (1 / 40 : ℝ) := by rwa [inv_le_iff_one_le_mul₀' hr] at e3
      rw [e1, e2]
      calc _ ≤ ρ ^ (1 / 40 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) htop (by norm_num)
        _ ≤ r * ρ ^ (1 / 40 : ℝ) * ρ ^ (1 / 40 : ℝ) := le_mul_of_one_le_left e4 e5
        _ = _ := by ring
    have hB' := inBalls_split C₃ ρ I
    have hc := h1 ρ (b1.trans hρM) I B X hB a3
    have hk := h3 ρ (b3.trans hρM) I B X hB a3
    have hS0 := errS_nonneg (a := P.δ / 4) hM0 a4
    have hw0 : 0 ≤ ρ ^ (-(P.δ / 4)) := Real.rpow_nonneg hρ0.le _
    have hD2 : D₂ * errS (P.δ / 4) rest ≤ D * errS (P.δ / 4) rest := mul_le_mul_of_nonneg_right (by simp only [D]; linarith) hS0
    have hD1 : D₁ * ρ ^ (-(P.δ / 4)) ≤ D * ρ ^ (-(P.δ / 4)) := mul_le_mul_of_nonneg_right (by simp only [D]; linarith) hw0
    have hD3 : D₃ * ρ ^ (-(P.δ / 4)) ≤ D * ρ ^ (-(P.δ / 4)) := mul_le_mul_of_nonneg_right (by simp only [D]; linarith) hw0
    have hR := (h2 M b2 rest I.split (splitReg C₃ ρ I) (C₃ * ρ) hB' a4).mono_err (mul_nonneg hD₂ hS0) hD2
    have hk' : CutBack Em P (D * ρ ^ (-(P.δ / 4))) ρ B (𝒞.op ρ B (Z.splitSym ρ I)) (𝒞.op ρ (adjReg B (2 * (𝒞.r₀ * ρ)) C₃ ρ) (Z.splitSym ρ I).adj) := by
      refine ⟨hk.norm.trans (by linarith), fun v Y' q hY hv => (hk.inv v Y' q hY hv).trans ?_, fun v Y' q hY hv y => (hk.adj v Y' q hY hv y).trans ?_⟩
      · exact mul_le_mul_of_nonneg_right hD3 ((norm_nonneg v).trans hv.norm)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD3 ((norm_nonneg v).trans hv.norm)) (norm_nonneg _)
    have hst : ∀ (v : T.Fam I) (Y' q : ℝ), 0 ≤ Y' → Real.exp (1 / Real.log ρ) * Y' ≤ P.Y → IsState Em 1 ρ Y' q B v →
        ∃ u, IsState Em r ρ (Real.exp (1 / Real.log ρ) * Y') ((1 + D * ρ ^ (-(P.δ / 4))) * q) (splitReg C₃ ρ I) u ∧ ‖𝒞.op ρ B (Z.splitSym ρ I) v - u‖ ≤ D * ρ ^ (-(P.δ / 4)) * q := fun v Y' q hY' hY hv => by
      have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
      obtain ⟨⟨u, hu, hu'⟩, -⟩ := hc.state v Y' q hY' hY hv
      exact ⟨u, IsState.relax hu le_rfl (mul_le_mul_of_nonneg_right (by linarith) hq) le_rfl, hu'.trans (mul_le_mul_of_nonneg_right hD1 hq)⟩
    have hlog : 0 ≤ 1 / Real.log ρ := one_div_nonneg.2 (Real.log_nonneg (by linarith))
    have key := back_cons (mul_nonneg hD hw0) (mul_nonneg hD hS0) (h6 b6 a4).1 hlog hst hk' htop' hR (ih I.split (splitReg C₃ ρ I) (C₃ * ρ) hB' a4)
    have e1 : D * errS (P.δ / 4) (ρ :: rest) = D * ρ ^ (-(P.δ / 4)) + D * errS (P.δ / 4) rest := by simp only [errS, List.map_cons, List.sum_cons]; ring
    have e2 : logS (ρ :: rest) = 1 / Real.log ρ + logS rest := by simp only [logS, List.map_cons, List.sum_cons]
    rw [e1, e2]
    exact key

end

end IsingCompleteness.Fin6
