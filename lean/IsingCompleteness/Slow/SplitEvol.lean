-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.SplitMain

/-!
# Lemmas 6.7 and 6.8 of the paper for the symbol without empty factors
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The bound of the energies before the step. -/
theorem energy_le {P : CalcParam} {L Y' : ℝ} (hL : 3 ≤ L) (h : (1 + 1 / Real.log L) * Y' ≤ P.Y) : Y' ≤ P.Y := by
  have h1 : 0 < Real.log L := Real.log_pos (by linarith)
  have h2 : 0 < 1 / Real.log L := by positivity
  have h3 := P.m_pos
  have h4 := P.Y_large
  rcases le_or_gt 0 Y' with h5 | h5
  · nlinarith
  · linarith

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- **The norm of the image of the splitting map.** -/
theorem split_norm (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) : ∀ r > 0, ∃ C' L₀ : ℝ, 0 ≤ C' ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → Y' ≤ P.Y → IsState Em r L Y' q B v →
    |‖𝒞.op L B (Z.splitSym L I) v‖ ^ 2 - ‖v‖ ^ 2| ≤ C' * L ^ (-(1 / 2) : ℝ) * q ^ 2 := by
  intro r hr
  obtain ⟨C₁, L₁, hC₁, hL₁, hcore⟩ := split_core 𝒞 h hε (C + 3) le_rfl (fun N => if N = 0 then 1 else 0) r hr
  obtain ⟨C₂, L₂, hunit⟩ := 𝒞.unit r hr 1
  obtain ⟨L₃, hL₃, hcell⟩ := exists_scale_le_exp (C + 3)
  refine ⟨C₁ + |C₂|, max L₁ (max L₂ L₃), by positivity, hL₁.trans (le_max_left _ _), fun L hL I B v Y' q hB hY hv => ?_⟩
  have h1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have h2 : L₂ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have h3 : L₃ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := hL₁.trans h1
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hB₃ : IsCell L (splitReg (C + 3) L I) := isCell_splitReg ((hcell L h3).trans (Real.exp_le_exp.2 (by have := Real.rpow_nonneg hL0.le (1 / 100); linarith)))
  have e1 := (hcore L h1 L 1 (fun _ _ => 1) I B v Y' q le_rfl (funSym_one P hL1) hB hB₃ hY hv).2
  have e2 : (Sym.diag fun _ _ _ _ => (1 : ℂ)).comp (Z.splitSym L I) = Z.splitSym L I := by
    funext w z n o t l
    rw [diag_comp (fun _ _ => 1) (Z.splitSym L I) w z o t l fun h0 => (lab_of_ne h0).choose_spec.2.1, one_mul]
  rw [e2, mul_one] at e1
  have e3 := hunit L h2 I B v Y' q hB hY hv
  set u := 𝒞.op L B (Z.splitSym L I) v
  set d := 𝒞.op L B (Sym.diag fun _ _ _ _ => 1) v
  have hs : L ^ (-((1 : ℕ) : ℝ)) ≤ L ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have e4 : ‖⟪v, d⟫_ℂ - ⟪v, v⟫_ℂ‖ ≤ |C₂| * L ^ (-(1 / 2) : ℝ) * q ^ 2 := by
    rw [← inner_sub_right]
    have e5 : ‖d - v‖ ≤ |C₂| * q * L ^ (-(1 / 2) : ℝ) := e3.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hq) hs (Real.rpow_nonneg hL0.le _) (by positivity))
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul hv.norm e5 (norm_nonneg _) hq).trans (le_of_eq (by ring)))
  have e6 : ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) = (⟪u, u⟫_ℂ - ⟪v, d⟫_ℂ) + (⟪v, d⟫_ℂ - ⟪v, v⟫_ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    push_cast
    simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e6]
  exact (norm_add_le _ _).trans ((add_le_add e1 e4).trans (le_of_eq (by ring)))

/-- **Lemma 6.7 (iv).** -/
theorem split_state_aux (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) : ∀ r > 0, ∃ r' > 0, ∀ N : ℕ, ∃ C' L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), IsCell L B → (1 + 1 / Real.log L) * Y' ≤ P.Y →
    IsState Em r L Y' q B v → (∃ u : T.Fam I.split, IsState Em r' L ((1 + 1 / Real.log L) * Y') ((1 + C' * L ^ (-(1 / 2) : ℝ)) * q) (splitReg C₃ L I) u ∧ ‖𝒞.op L B (Z.splitSym L I) v - u‖ ≤ C' * q * L ^ (-(N : ℝ))) ∧
      |‖𝒞.op L B (Z.splitSym L I) v‖ ^ 2 - ‖v‖ ^ 2| ≤ C' * L ^ (-(1 / 2) : ℝ) * q ^ 2 := by
  intro r hr
  obtain ⟨M, K, R, -, hS⟩ := exists_split_consts h hε
  obtain ⟨C₁, L₁, hC₁, hL₁, hnorm⟩ := split_norm 𝒞 h hε r hr
  obtain ⟨r₁, hr₁, hloc₀⟩ := 𝒞.localize K r hr
  refine ⟨r₁ / 2, by positivity, fun N => ?_⟩
  obtain ⟨C₂, L₂, hloc⟩ := hloc₀ (N + 1)
  obtain ⟨L₃, hL₃, hcell⟩ := exists_scale_le_exp (C + 2)
  obtain ⟨L₄, hL₄, habs⟩ := exists_absorb C₂ r₁ hr₁
  refine ⟨C₁ + |C₂|, max (max L₁ L₂) (max (max L₃ L₄) 3), fun L hL I B v Y' q hB hY hv => ?_⟩
  have h1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have h2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have h3 : L₃ ≤ L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have h4 : L₄ ≤ L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have h5 : 3 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := hL₁.trans h1
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hY' := energy_le h5 hY
  have e1 := hnorm L h1 I B v Y' q hB hY' hv
  have hs : 0 ≤ L ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hL0.le _
  refine ⟨?_, e1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hs) (sq_nonneg q))⟩
  have hB₂ : IsCell L (splitReg (C + 2) L I) := isCell_splitReg ((hcell L h3).trans (Real.exp_le_exp.2 (by have := Real.rpow_nonneg hL0.le (1 / 100); linarith)))
  obtain ⟨u, e2, e2'⟩ := hloc L h2 I I.split (Z.splitSym L I) 1 B (splitReg (C + 2) L I) v Y' q (hS L L I hL1 le_rfl).2.1 hB hB₂ hY' hv fun w x n o t l hl h0 _ i =>
    dist_grid_le hL0 ((h.near hL0 (hl.adm P.m_pos P.Y_large) (sv_ne h0)).2.2 i)
  have hC₂ := abs_nonneg C₂
  have hq' : q ≤ (1 + (C₁ + |C₂|) * L ^ (-(1 / 2) : ℝ)) * q := le_mul_of_one_le_left hq (by nlinarith [mul_nonneg hC₁ hs, mul_nonneg hC₂ hs])
  have hN : ∀ s : ℝ, -((N + 1 : ℕ) : ℝ) ≤ s → ‖𝒞.op L B (Z.splitSym L I) v - u‖ ≤ |C₂| * q * L ^ s := fun s hs' => by
    refine e2'.trans ?_
    rw [mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hq) (Real.rpow_le_rpow_of_exponent_le hL1 hs') (Real.rpow_nonneg hL0.le _) (by positivity)
  refine ⟨u, e2.widen (fun x => ?_) ?_ ?_, (hN (-(N : ℝ)) (by push_cast; linarith)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hq) (Real.rpow_nonneg hL0.le _))⟩
  · rintro ⟨f, y⟩ ⟨y', hy', hd⟩
    have e3 : 𝒞.r₀ * L ≤ 1 * L := mul_le_mul_of_nonneg_right (by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, h.c_le]) hL0.le
    refine (dist_triangle _ _ _).trans ((add_le_add hd hy').trans ?_)
    change 𝒞.r₀ * L + (C + 2) * L ≤ C₃ * L
    nlinarith
  · have e6 : 0 ≤ C₁ * L ^ (-(1 / 2) : ℝ) := mul_nonneg hC₁ hs
    have e8 : ‖𝒞.op L B (Z.splitSym L I) v‖ ≤ (1 + C₁ * L ^ (-(1 / 2) : ℝ)) * q := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (by linarith) hq) |>.2
      have e4 := (abs_le.1 e1).2
      have e5 : ‖v‖ ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv.norm 2
      nlinarith [mul_nonneg e6 (sq_nonneg q), mul_nonneg (mul_nonneg e6 e6) (sq_nonneg q)]
    have e9 := hN (-(1 / 2)) (by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have e10 : ‖u‖ ≤ ‖𝒞.op L B (Z.splitSym L I) v‖ + ‖𝒞.op L B (Z.splitSym L I) v - u‖ := by
      have := norm_sub_le (𝒞.op L B (Z.splitSym L I) v) (𝒞.op L B (Z.splitSym L I) v - u)
      rwa [sub_sub_cancel] at this
    linarith
  · have e7 := habs L h4
    calc C₂ * 1 * q * Real.exp (-(r₁ * L ^ (1 / 20 : ℝ))) = q * (C₂ * Real.exp (-(r₁ * L ^ (1 / 20 : ℝ)))) := by ring
      _ ≤ q * Real.exp (-(r₁ / 2 * L ^ (1 / 20 : ℝ))) := mul_le_mul_of_nonneg_left e7 hq
      _ ≤ _ := mul_le_mul_of_nonneg_right hq' (Real.exp_pos _).le

/-- **Lemma 6.7 (iii).** -/
theorem split_evol_aux (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) : ∀ r > 0, ∃ C' L₀ : ℝ, ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q τ : ℝ), IsCell L B → (1 + 1 / Real.log L) * Y' ≤ P.Y → |τ| ≤ 1 → IsState Em r L Y' q B v →
    ‖𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (Z.splitSym L I) (T.evolF I τ v) - T.evolF I.split τ (𝒞.op L B (Z.splitSym L I) v)‖ ≤ C' / L * q := by
  intro r hr
  obtain ⟨M₁, K₁, R, hR, hS⟩ := exists_split_consts h hε
  obtain ⟨M₂, hM₂⟩ := exists_step_DB h
  let R₂ : ℕ := ⌈C⌉₊ + 4
  let K₂ : ℕ → ℝ := splitK P M₂ R₂
  let K : ℕ → ℝ := fun N => |K₁ N| + |K₂ N|
  have hK1 : ∀ N, K₁ N ≤ K N := fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hK2 : ∀ N, K₂ N ≤ K N := fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨Cf, Lf, hflow⟩ := 𝒞.flow K r hr
  obtain ⟨Cn, Ln, hnorm⟩ := 𝒞.norm_le K
  obtain ⟨La, hadd⟩ := 𝒞.add K
  obtain ⟨Le, hLe1, hLe⟩ := exists_scale_le_exp (max R R₂)
  have hc := h.c_pos
  refine ⟨|Cf| + (|K 0| + |Cn|), max (max Lf Ln) (max (max La Le) (max 3 (8 / c))), fun L hL I B v Y' q τ hB hY hτ hv => ?_⟩
  have h1 : Lf ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have h2 : Ln ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have h3 : La ≤ L := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have h4 : Le ≤ L := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL
  have h5 : 3 ≤ L := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have h6 : 8 / c ≤ L := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hcL : 8 ≤ c * L := by rw [div_le_iff₀ hc] at h6; linarith
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hY' := energy_le h5 hY
  obtain ⟨hlike, hsym, -⟩ := hS L L I hL1 le_rfl
  have hlikeF := flow_like (Z := Z) h hε I hL1 hcL hτ fun w x n o t l hl => (hM₂ L τ I w x n o t l hL1 hτ hl).2
  have hlikeD := step_like (Z := Z) h hε I hL1 hcL hτ fun w x n o t l hl => (hM₂ L τ I w x n o t l hL1 hτ hl).1
  have sS := hsym.mono hK1
  have sF := (hlikeF.isSym hL1).mono hK2
  have sD := (hlikeD.isSym hL1).mono hK2
  have h13 : Real.exp (L ^ (1 / 100 : ℝ)) ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := Real.exp_le_exp.2 (by have := Real.rpow_nonneg hL0.le (1 / 100); linarith)
  have r1 : (R : ℝ) * L ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := ((mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le).trans (hLe L h4)).trans h13
  have r2 : (R₂ : ℝ) * L ≤ Real.exp (3 * L ^ (1 / 100 : ℝ)) := ((mul_le_mul_of_nonneg_right (le_max_right _ _) hL0.le).trans (hLe L h4)).trans h13
  have tS : ∀ B : Reg I, Tame P 𝒞.r₀ L B (Z.splitSym L I) := fun B => hlike.tame hL0 B _ fun _ _ => r1
  have tF : Tame P 𝒞.r₀ L B ((Z.splitSym L I).flow τ) := hlikeF.tame hL0 B _ fun _ _ => r2
  have tD : Tame P 𝒞.r₀ L B (Z.stepSym L τ I) := hlikeD.tame hL0 B _ fun _ _ => r2
  have e1 := hflow L h1 I I.split (Z.splitSym L I) 1 τ B v Y' q sS sF hτ hB (tS _) tF hY' hv
  have e2 : (Z.splitSym L I).flow τ = fun w z n o t l => Z.splitSym L I w z n o t l + Z.stepSym L τ I w z n o t l := by
    funext w z n o t l
    exact (add_sub_cancel _ _).symm
  have e3 := hadd L h3 B (Z.splitSym L I) (Z.stepSym L τ I) 1 (1 / L) sS sD hB (tS B) tD
  rw [← e2] at e3
  have e4 := hnorm L h2 I I.split (Z.stepSym L τ I) (1 / L) (|K 0| * (1 / L)) B sD hB tD sD.supLE
  have hdec : L ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith [P.δ_pos])
  have hiL : 0 ≤ 1 / L := by positivity
  have e5 : ‖𝒞.op L B (Z.stepSym L τ I) v‖ ≤ (|K 0| + |Cn|) * (1 / L) * q := by
    refine ((𝒞.op L B (Z.stepSym L τ I)).le_opNorm v).trans (mul_le_mul (e4.trans ?_) hv.norm (norm_nonneg v) (by positivity))
    have : Cn * (1 / L) * L ^ (-(P.δ / 4)) ≤ |Cn| * (1 / L) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hiL) (Real.rpow_nonneg hL0.le _)).trans (mul_le_of_le_one_right (by positivity) hdec)
    linarith
  have e6 : L ^ (-(3 / 2) : ℝ) ≤ 1 / L := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have e7 : 𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (Z.splitSym L I) (T.evolF I τ v) - T.evolF I.split τ (𝒞.op L B (Z.splitSym L I) v) =
      (𝒞.op L (Reg.nbhd (L ^ (1 / 4 : ℝ)) B) (Z.splitSym L I) (T.evolF I τ v) - T.evolF I.split τ (𝒞.op L B ((Z.splitSym L I).flow τ) v)) + T.evolF I.split τ (𝒞.op L B (Z.stepSym L τ I) v) := by
    rw [e3, _root_.add_apply, map_add]
    abel
  rw [e7]
  refine (norm_add_le _ _).trans ((add_le_add e1 ((norm_evolF_le _ _ _).trans e5)).trans ?_)
  have e8 : Cf * 1 * q * L ^ (-(3 / 2) : ℝ) ≤ |Cf| * q * (1 / L) := by
    rw [mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hq) e6 (Real.rpow_nonneg hL0.le _) (by positivity)
  refine (add_le_add e8 le_rfl).trans (le_of_eq ?_)
  ring

/-- **Lemma 6.7 (ii) and Lemma 6.8 (ii).** -/
theorem split_value_aux (h : FarH Z P.m P.Y c C) (hε : P.ε₂ ≤ c / 8) (C₃ : ℝ) (hC₃ : C + 3 ≤ C₃) (K : ℕ → ℝ) : ∀ r > 0, ∃ C' L₀ : ℝ, ∀ L₁ ≥ L₀, ∀ (L A : ℝ) (f : ∀ n, (Fin n → Pt) → ℂ) (I : Idx) (B : Reg I) (v : T.Fam I) (Y' q : ℝ),
    L₁ ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) → FunSym P K L₁ A f → IsCell L₁ B → IsCell L₁ (splitReg C₃ L I) → (1 + 1 / Real.log L₁) * Y' ≤ P.Y → IsState Em r L₁ Y' q B v →
    ‖𝒞.op L B (Z.splitSym L I) v‖ ≤ 3 * q →
      ‖⟪𝒞.op L B (Z.splitSym L I) v, 𝒞.op L₁ (splitReg C₃ L I) (Sym.diag fun _ n _ l => f n l) (𝒞.op L B (Z.splitSym L I) v)⟫_ℂ - ⟪v, 𝒞.op L₁ B (Sym.diag fun _ n _ l => f n l) v⟫_ℂ‖ ≤ C' * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2 := by
  intro r hr
  obtain ⟨M₁, K₁, R, hR, hS⟩ := exists_split_consts h hε
  let K₂ : ℕ → ℝ := fun N => |K₁ N| + |K N|
  have hK1 : ∀ N, K₁ N ≤ K₂ N := fun N => (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hK2 : ∀ N, K N ≤ K₂ N := fun N => (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨C₁, Lo, hC₁, hLo, hcore⟩ := split_core 𝒞 h hε C₃ hC₃ K r hr
  obtain ⟨Cs, Ls, hscale⟩ := 𝒞.scale K₂ r hr 1
  obtain ⟨Cc, Lc, hcomp⟩ := 𝒞.comp K₂ r hr
  obtain ⟨Cn, Ln, hnorm⟩ := 𝒞.norm_le K₂
  obtain ⟨Lt, htame⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨Le, hLe1, hLe⟩ := exists_scale_le_exp R
  have hr1 : 𝒞.r₀ ≤ 1 := by linarith [𝒞.r₀_small, P.ε₀_small, P.ε₀_pos, h.c_le]
  let D : ℝ := |K₂ 0| + |Cn|
  have hD : 0 ≤ D := by positivity
  refine ⟨D * |Cs| * (3 + C₁) + C₁ * |Cc| + C₁, max (max (max Lo Le) Ls) (max (max Lc Ln) (max Lt 3)), fun L₁ hL₁ L A f I B v Y' q hL hLexp hf hB hB₃ hY hv hu2 => ?_⟩
  have h1 : Lo ≤ L₁ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL₁
  have h1e : Le ≤ L₁ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL₁
  have h2 : Ls ≤ L₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL₁
  have h3 : Lc ≤ L₁ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL₁
  have h4 : Ln ≤ L₁ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL₁
  have h5 : Lt ≤ L₁ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL₁
  have h6 : 3 ≤ L₁ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL₁
  have h1' : 1 ≤ L₁ := by linarith
  have hL₁0 : 0 < L₁ := one_pos.trans_le h1'
  have hL0 : 0 < L := hL₁0.trans_le hL
  have hq : 0 ≤ q := (norm_nonneg v).trans hv.norm
  have hA := hf.amp
  have hC₃0 : 0 ≤ C₃ := by linarith [h.C_ge]
  have hY' := energy_le h6 hY
  obtain ⟨hlike, hsym, -⟩ := hS L L₁ I h1' hL
  obtain ⟨-, hsymL, -⟩ := hS L L I (h1'.trans hL) le_rfl
  have hrad : ∀ x : I.split.W, I.split.ι x → (R : ℝ) * L ≤ Real.exp (3 * L₁ ^ (1 / 100 : ℝ)) := fun x i => by
    have h7 := cell_radius (mul_nonneg hC₃0 hL0.le) hB₃ x i
    have h8 : (R : ℝ) * L ≤ C₃ * L := mul_le_mul_of_nonneg_right (hR.trans hC₃) hL0.le
    exact (h8.trans h7).trans (Real.exp_le_exp.2 (by have := Real.rpow_nonneg hL₁0.le (1 / 100); linarith))
  have htS : ∀ M, L₁ ≤ M → M ≤ L → Tame P 𝒞.r₀ M B (Z.splitSym L I) := fun M hM hM' => (hS L M I (h1'.trans hM) hM').1.tame hL0 B _ fun x i =>
    (hrad x i).trans (Real.exp_le_exp.2 (by have := Real.rpow_le_rpow hL₁0.le hM (by norm_num : (0 : ℝ) ≤ 1 / 100); linarith))
  have htf : Tame P 𝒞.r₀ L₁ (splitReg C₃ L I) (Sym.diag fun _ n _ l => f n l) := htame L₁ h5 I.split _ _ hB₃
  have hfs : IsSym P K₂ L₁ A (Sym.diag (I := I.split) fun _ n _ l => f n l) := (hf.isSym hL₁0 I.split).mono hK2
  have hdec : L₁ ^ (-(P.δ / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1' (by linarith [P.δ_pos])
  have hs : 0 ≤ L₁ ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hL₁0.le _
  have hs1 : L₁ ^ (-((1 : ℕ) : ℝ)) ≤ L₁ ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le h1' (by norm_num)
  obtain ⟨b1, b2⟩ := hcore L₁ h1 L A f I B v Y' q hL hf hB hB₃ hY' hv
  have b3 := hscale L₁ h2 L I I.split (Z.splitSym L I) 1 B v Y' q hL hLexp (hsym.mono hK1) (hsymL.mono hK1) hB htS hY' hv
  have b4 := hcomp L₁ h3 I I.split I.split (Z.splitSym L I) (Sym.diag fun _ n _ l => f n l) 1 A B (splitReg C₃ L I) v Y' q (hsym.mono hK1) hfs hB hB₃ hY' hv
    (fun w x n o t l hl h0 hin i => (reach h hL₁0 hL 𝒞.r₀_pos.le hr1 hC₃ B hl h0 hin i).trans Set.inter_subset_left) htf
  have b5 : ‖𝒞.op L₁ (splitReg C₃ L I) (Sym.diag fun _ n _ l => f n l)‖ ≤ D * A := by
    refine (hnorm L₁ h4 I.split I.split _ A (|K₂ 0| * A) (splitReg C₃ L I) hfs hB₃ htf hfs.supLE).trans ?_
    have : Cn * A * L₁ ^ (-(P.δ / 4)) ≤ |Cn| * A := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hA) (Real.rpow_nonneg hL₁0.le _)).trans (mul_le_of_le_one_right (by positivity) hdec)
    simp only [D]
    linarith
  set u := 𝒞.op L B (Z.splitSym L I) v
  set u₁ := 𝒞.op L₁ B (Z.splitSym L I) v
  set X := 𝒞.op L₁ (splitReg C₃ L I) (Sym.diag fun _ n _ l => f n l)
  set g := 𝒞.op L₁ B ((Sym.diag fun _ n _ l => f n l).comp (Z.splitSym L I)) v
  set d := ⟪v, 𝒞.op L₁ B (Sym.diag fun _ n _ l => f n l) v⟫_ℂ
  have c1 : ‖u - u₁‖ ≤ |Cs| * q * L₁ ^ (-(1 / 2) : ℝ) := b3.trans (by
    rw [mul_one]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hq) hs1 (Real.rpow_nonneg hL₁0.le _) (by positivity))
  have c2 : ‖⟪u - u₁, X u⟫_ℂ‖ ≤ (|Cs| * q * L₁ ^ (-(1 / 2) : ℝ)) * (D * A * (3 * q)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul c1 ((X.le_opNorm u).trans (mul_le_mul b5 hu2 (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
  have c3 : ‖⟪u₁, X (u - u₁)⟫_ℂ‖ ≤ (C₁ * q) * (D * A * (|Cs| * q * L₁ ^ (-(1 / 2) : ℝ))) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul b1 ((X.le_opNorm _).trans (mul_le_mul b5 c1 (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
  have c4 : ‖⟪u₁, X u₁ - g⟫_ℂ‖ ≤ (C₁ * q) * (|Cc| * A * q * L₁ ^ (-(1 / 2) : ℝ)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul b1 (b4.trans (by rw [mul_one]; gcongr; exact le_abs_self _)) (norm_nonneg _) (by positivity))
  have c5 : ⟪u, X u⟫_ℂ - d = ⟪u - u₁, X u⟫_ℂ + ⟪u₁, X (u - u₁)⟫_ℂ + ⟪u₁, X u₁ - g⟫_ℂ + (⟪u₁, g⟫_ℂ - d) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [c5]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add c2 c3)) c4)) b2).trans (le_of_eq ?_))
  ring

end

end IsingCompleteness
